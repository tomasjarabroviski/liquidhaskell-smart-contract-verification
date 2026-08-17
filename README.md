# Verificación de Smart Contracts con LiquidHaskell

Primera Parte del Proyecto de la tesis: verificación de un módulo `MapWithBalance` (mapa asociativo con balance)
usando tipos de refinamiento (LiquidHaskell) sobre operaciones como `setWB`, `removeWB` y `addWB`.

## Requisitos

- **GHC 9.8.2**
- **Cabal** (probado con `cabal-install 3.14.2.0`)
- **LiquidHaskell 0.9.8.2** (se instala automáticamente como dependencia vía `cabal build`, ver `lh-test.cabal`)
- Un solver SMT compatible con LiquidHaskell instalado y en el `PATH` (por defecto **Z3**; también puede usarse CVC4)

### Instalación de GHC/Cabal (recomendado: ghcup)

`ghcup` funciona igual en Linux y macOS. Si no tenés GHC 9.8.2 instalado:

```bash
# Si no tenés ghcup instalado (Linux o macOS):
curl --proto '=https' --tlsv1.2 -sSf https://get-ghcup.haskell.org | sh

# Instalar y setear GHC 9.8.2
ghcup install ghc 9.8.2
ghcup set ghc 9.8.2
ghcup install cabal recommended
```

Verificar que quedó bien seteado:

```bash
ghc --version
# The Glorious Glasgow Haskell Compilation System, version 9.8.2
```

### Instalación de Z3 (solver SMT)

**Linux (Debian/Ubuntu):**

```bash
sudo apt install z3
```

**macOS (con Homebrew):**

```bash
brew install z3
```

**Verificar en ambos casos:**

```bash
z3 --version
```

### Agregar Z3 al PATH (solo si `z3 --version` falla)

En la gran mayoría de los casos **no hace falta tocar nada**: tanto `apt` (Linux) como
`brew` (macOS) instalan el binario en una ubicación que ya está en el `PATH` por defecto
(`/usr/bin/z3` o `/opt/homebrew/bin/z3` / `/usr/local/bin/z3` según sea Mac con chip Apple
Silicon o Intel).

Si al correr `z3 --version` da `command not found`, revisar dónde quedó instalado y agregarlo
manualmente:

```bash
# Encontrar dónde está el binario
which z3        # si esto no devuelve nada, buscar con:
brew --prefix z3   # en macOS, te da la ruta de instalación

# Agregar al PATH (ejemplo en macOS con Homebrew en Apple Silicon)
echo 'export PATH="/opt/homebrew/bin:$PATH"' >> ~/.zshrc
source ~/.zshrc
```

En Linux, si se instaló manualmente (no vía `apt`) en una ruta custom, el patrón es el mismo
pero editando `~/.bashrc` en vez de `~/.zshrc`.

LiquidHaskell busca el binario `z3` directamente en el `PATH` del proceso que corre `cabal build`,
así que alcanza con que `z3 --version` funcione en la misma terminal donde se ejecuta el build.

## Cómo buildear el proyecto

Desde la raíz del proyecto (donde está `lh-test.cabal`, adentro de la carpeta LiquidHaskell):

```bash
cabal clean
cabal build
```

`cabal clean` no es estrictamente necesario en un clon nuevo (no hay caché previo), pero se
recomienda igual para evitar falsos negativos si se vuelve a buildear después de tocar
las specs de LiquidHaskell.

### Qué esperar en la salida

Durante el build, LiquidHaskell corre automáticamente como plugin de GHC (`-fplugin=LiquidHaskell`,
configurado en `lh-test.cabal`) y chequea cada módulo. Una compilación exitosa se ve así:

```
[1 of 5] Compiling Map

**** LIQUID: SAFE (770 constraints checked) ************************************
[2 of 5] Compiling MapWithBalance   ( src/MapWithBalance.hs, dist-newstyle/build/x86_64-linux/

**** LIQUID: SAFE (480 constraints checked) ************************************
[3 of 5] Compiling BankExamples     ( src/BankExamples.hs, dist-newstyle/build/x86_64-linux/ghc-9.

**** LIQUID: SAFE (392 constraints checked) ************************************
[4 of 5] Compiling AnotherVerySimpleBankExample ( src/AnotherVerySimpleBankExample.hs, 

**** LIQUID: SAFE (38 constraints checked) *************************************
[5 of 5] Compiling MyLib            ( src/MyLib.hs, dist-newstyle/build/x86_64-linux/ghc-9.8.2/

**** LIQUID: SAFE (8 constraints checked) **************************************
```

`LIQUID: SAFE (N constraints checked)` en cada módulo indica que **todas las
obligaciones de prueba (VCs) generadas por los tipos de refinamiento fueron
verificadas exitosamente por el solver SMT**. Si algún refinamiento no se puede
probar, LiquidHaskell marca el error en la línea correspondiente y el build
falla (no genera el binario), en lugar de compilar código no verificado.

## Estructura del proyecto

```
lh-test/
├── src/
│   ├── Map.hs              -- Map k v: asociación clave-valor con measures
│                               (toSet, sumBids) y lemas de soporte
│   ├── MapWithBalance.hs   -- BalancedMap: invariante de balance sobre Map,
│                               operaciones setWB / removeWB / addWB verificadas
│   └── MyLib.hs
│
│   └── BankExamples.hs     -- Ejemplos de contrato con su traduccion a operaciones tipicos
│                               (Deposito, transferencia, etc)      
│
│   └── AnotherVerySimpleBankExamples.hs    -- Ejemplo muy sencillo de traduccion de contrato
│                                              con un posible typo para ver como se comportaria 
│                                              el error   
├── app/                       
│   └── Main.hs
└── lh-test.cabal
```

## Notas técnicas

- El proyecto fija `base ^>=4.19.1.0` en `lh-test.cabal`, que corresponde
  exactamente a la versión de `base` distribuida con GHC 9.8.2. Por eso el
  build no resuelve con otra versión de GHC sin ajustar esta restricción.
- Si se usa VS Code + HLS para editar el código, tener en cuenta que HLS
  mantiene su propio caché incremental de LiquidHaskell, separado del build
  de `cabal`. Si aparecen errores en el editor que no se reproducen con
  `cabal build`, se recomienda apagar el servidor LSP y trabajar desde la consola
  (`Ctrl+Shift+P` → "Haskell: Stop Haskell LSP Server").

## Archivos que no se versionan (`.gitignore`)

El proyecto genera artefactos de build y de verificación que no deben subirse al repo:

```gitignore
dist-newstyle/
.liquid/
*.hi
*.o
.ghc.environment.*
```

- `dist-newstyle/` — output de cabal (binarios, interfaces compiladas).
- `.liquid/` — caché de LiquidHaskell (constraints y queries SMT intermedias).
  Es específico de cada máquina/build y puede causar problemas si se clona en otra
  computadora, así que nunca debería versionarse.
