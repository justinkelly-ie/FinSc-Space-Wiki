# Sterling Definitions in `FinSc-Space`

`FinSc-Space` is the **Layer 2** observer-free geometry and blind evolution library built directly over `FinSc-Box`. Its modules divide cleanly into three roles:
- `FinScSpace.Geometry.Affine` — emergent spatial atoms (`axisAtom`), coordinate bases (`AxisBasis`), dimension-polymorphic metric `SymForm` pairings (`blueMetric`, `redMetric`, `greenMetric2`), Archimedes' quadrea (`archimedesQuadrea`), intrinsic $3\times 3$ vertex Gram determinants (`detSymMaxel3`), and universal polynomial-ring `QTT 0` theorems over `Box BoxInt (Space n)`.
- `FinScSpace.Geometry.Projective` — division-free projective `Proportion`s, metric-polymorphic spreads and crosses (`spreadBetween`, `crossBetween`, `spreadFromQuadrances`), universal `QTT 0` proofs of the Spread Law, Cross Law, and Blue+Red Triple Spread Laws, a unified metric-parameterized `Rotor` unifying $SO(3;\mathbb{Q})$ quaternions and $SO(1,2;\mathbb{Q})$ Wildberger Dihedrons, and $\mathbb{D}\otimes\mathbb{D}$ `AntisymForm` quaternion realizations.
- `FinScSpace.Dynamics.{Evolution, FlatUniverse, HereditaryUniverse}` — frame-blind local quadratic exchange (`EvolutionState k`, `FlatBlackBox k`, `HereditaryBlackBox`). Crucially, `Dynamics` may import `Geometry.Affine` (so space remains translation-covariant without baking in global angles or preferred frames) and **never** imports `Geometry.Projective`.

```idris
module Wiki.SpaceSterlingSpec

import FinScBox
import FinScSpace

%default total
```

## Sterling Definition Audit Table (`FinSc-Space`)

Following *Rebuilding Pure Mathematics*, each named `data` or `record` type in `FinSc-Space` is classified below against its explicit **Recognition** and **Equality** procedures:

| Type | Module & Definition | Sterling? | Recognition, Equality & Rationale |
| :--- | :--- | :--- | :--- |
| `Proportion` | `Geometry.Projective` — `record Proportion (propNum, propDen : BoxInt)` | **Yes** | **Recognition:** `isValidProportion` excludes `[0 : 0]` (`isAffineRatio` additionally excludes `den == 0`). **Equality:** cross-multiplication `p1.propNum * p2.propDen == p2.propNum * p1.propDen` restricted to valid proportions, preserving transitivity. |
| `Rotor` | `Geometry.Projective` — `record Rotor (rotorScalar : BoxInt, rotorBivector : Box BoxInt (Fin 3))` | **Yes** | **Recognition:** `isValidRotor` checks AVL invariants on `rotorBivector` and excludes `(0, [])`. **Equality:** exact spinor `Eq Rotor` (plus projective $\mathbb{P}^3$ ray equivalence `sameProjectiveRotor`). |
| `CausalLorentzType` | `Geometry.Projective` — 5-way causal regime enum | **Yes** | Finite 5-constructor inductive type; structural `Eq CausalLorentzType`. |
| `StepMode` | `Dynamics.Evolution` — `ModeLinear \| ModeFactor Nat Nat` | **Yes** | Finite tagged sum over `Nat`; structural `Eq StepMode`. |
| `DynamicsParams` | `Dynamics.Evolution` — 7-field step-parameter bundle | **Yes** | **Recognition:** `isValidDynamicsParams` (`dpGenM0 >= 2`, positive divisors, `0 <= dpDecayNum <= dpDecayDen`, positive `ModeFactor` counts). **Equality:** `Eq DynamicsParams`. |
| `EvolutionState k` | `Dynamics.Evolution` — `(polarityMaxel, loadMaxel, throttleMaxel)` | **Yes** | **Recognition:** `isCanonicalEvolutionState` checks `isCanonicalMaxel` on all 3 channels. **Equality:** `Ord k => Eq (EvolutionState k)`. |
| `PacedPassAcc k` | `Dynamics.Evolution` — internal sweep accumulator | **Yes** | Canonical `Maxel` channels + `Nat` yield/skip counters; `Ord k => Eq (PacedPassAcc k)`. |
| `RootUnpackAcc` | `Dynamics.HereditaryUniverse` — `(keptNonField, stateData)` | **Yes** | Decoded `Box` + `EvolutionState PureMultiset`; `Eq RootUnpackAcc`. |
| `AxisBasis k` | `Geometry.Affine` — basis adapter record | **No (Adapter Record)** | Bundles coordinate conversion procedures (`axisStep`, `isOddAxis`, `toSiteMSet`, `fromSiteMSet`); equality is over its finite basis key trees (`baseAxes`, `unitAxes`), not the functions. |
| `FlatBlackBox k` | `Dynamics.FlatUniverse` — linear `App1` universe handle | **No (Linear Handle)** | Opaque QTT `1` runtime handle preventing unmediated internal reads; `closeFlat0D` extracts the Sterling `EvolutionState k`. |
| `HereditaryBlackBox` | `Dynamics.HereditaryUniverse` — linear `App1` `Configuration` handle | **No (Linear Handle)** | Opaque QTT `1` runtime handle enforcing closed causal evolution; `closeHereditary0D` extracts the Sterling `Configuration` (`PureMultiset`). |

## Compile-Time `QTT 0` Sterling Verification

```idris
public export
0 prfSpaceSterlingSuite :
  (let pZero = MkProportion 0 0
       pHalf = MkProportion 1 2
       pTwo4 = MkProportion 2 4
       rBad  = MkRotor 0 BoxLeaf
       r1    = MkRotor 2 (vec3Box 1 (-1) 2)
       r2    = MkRotor (3 * r1.rotorScalar) (scaleM (MkBoxInt 3) r1.rotorBivector)
       st    = seedBoundDipole (spaceBasis {n = 2}) [0, 0] [0, 1] 10
       pa    = MkPacedPassAcc st.polarityMaxel st.throttleMaxel 2 1
       ua    = MkRootUnpackAcc BoxLeaf (seedBoundDipole (pureMSetBasis 2) [0, 0] [0, 1] 10)
   in not (isValidProportion pZero) &&
      isValidProportion pHalf &&
      isAffineRatio pHalf &&
      (pHalf == pTwo4) &&
      not (pZero == pHalf) &&
      not (isValidRotor rBad) &&
      isValidRotor r1 &&
      sameProjectiveRotor r1 r2 &&
      isCanonicalEvolutionState st &&
      (st == st) &&
      (pa == pa) &&
      (ua == ua) &&
      (ModeLinear == ModeLinear) &&
      isValidDynamicsParams (canonDynamicsParams ModeLinear) &&
      not (isValidDynamicsParams (MkDynamicsParams (ModeFactor 0 1) 7 0 16 7 32 1)) &&
      isJust (toSubsetBy isValidProportion pHalf) &&
      isNothing (toSubsetBy isValidProportion pZero) &&
      (canonDynamicsParams ModeLinear == canonDynamicsParams ModeLinear) &&
      (HyperbolicLorentzBoost == HyperbolicLorentzBoost)) = True
prfSpaceSterlingSuite = Refl
```
