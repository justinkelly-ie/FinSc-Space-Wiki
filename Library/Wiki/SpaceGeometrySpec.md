# Rational Geometry, Special Relativity & Regge Curvature in `FinSc-Space`

`FinSc-Space` builds affine and projective geometry over `FinSc-Box` with zero floating-point approximations, zero transcendental $\sin/\cos/\arccos$ functions, and zero square roots. Instead, `Box BoxInt (Space n)` serves directly as the exact free Laurent polynomial ring $\mathbb{Z}[x_0^{\pm 1}, \dots, x_{n-1}^{\pm 1}]$, so fundamental trigonometric and relativistic laws become finite **compile-time (`QTT 0`) `Refl` normal-form checks** over arbitrary coordinates.

```idris
module Wiki.SpaceGeometrySpec

import FinScBox
import FinScSpace

%default total
```

---

## 1. Affine Metrics, Archimedes' Quadrea & Universal Polynomial Identities

Given three quadrances $(Q_1, Q_2, Q_3)$ between three vertices, **Archimedes' quadrea** is the pure integer polynomial:

$$A(Q_1, Q_2, Q_3) = (Q_1 + Q_2 + Q_3)^2 - 2(Q_1^2 + Q_2^2 + Q_3^2) = 4 Q_1 Q_2 - (Q_1 + Q_2 - Q_3)^2.$$

In Euclidean geometry, $A = 16 \cdot \text{Area}^2$. Its zero locus $A = 0$ is Wildberger's **Triple Quad Formula**, characterizing collinear triples without square roots. Rather than checking a finite list of numerical triples, `FinScSpace.Geometry.Affine` evaluates polynomials on the free generators `polyVar i` of `Box BoxInt (Space n)`—certifying three universal identities at compile time:
- `prfArchimedesSymmetryUniversal`: equality of symmetric and polarized Archimedes forms in $\mathbb{Z}[q_1, q_2, q_3]$,
- `prfTripleQuadUniversal`: $A(d_1^2, d_2^2, (d_1 + d_2)^2) = 0$ universally in $\mathbb{Z}[d_1, d_2]$,
- `prfThreeFoldQuadreaUniversal`: Wildberger's Chromogeometry **Three-Fold Quadrea Theorem** ($A_{\text{Blue}} = -A_{\text{Red}} = -A_{\text{Green}}$) universally in $\mathbb{Z}[x_1, y_1, x_2, y_2]$.

```idris
public export
0 prfUniversalAffineAndBoostTheoremsHold :
  (FinScSpace.Geometry.Affine.prfArchimedesSymmetryUniversal = Refl,
   FinScSpace.Geometry.Affine.prfTripleQuadUniversal = Refl,
   FinScSpace.Geometry.Affine.prfThreeFoldQuadreaUniversal = Refl,
   FinScSpace.Geometry.Projective.prfRedBoostFromPythTriple = Refl)
prfUniversalAffineAndBoostTheoremsHold = (Refl, Refl, Refl, Refl)
```

---

## 2. Projective Spread Law & Why It Drives Special Relativity

Under **any** symmetric bilinear metric `Maxel` $g$ (`SymForm`), the **spread** and **cross** between two displacements $u, v$ are purely rational `Proportion`s computed from their $2\times 2$ Gram determinant:

$$s_g(u, v) = \frac{Q_g(u) Q_g(v) - \langle u, v \rangle_g^2}{Q_g(u) Q_g(v)}, \qquad c_g(u, v) = \frac{\langle u, v \rangle_g^2}{Q_g(u) Q_g(v)}, \qquad s_g + c_g = 1.$$

Because `prfSpreadAndCrossLawUniversal` proves $4 \det(\text{Gram}_i) = A(Q_1, Q_2, Q_3)$ universally over the symbolic Gram matrix $\mathbb{Z}[g_{11}, g_{12}, g_{22}]$, the **Spread Law** ($s_1/Q_1 = s_2/Q_2 = s_3/Q_3$) and **Cross Law** hold identically across **every** dimension and signature—including `(1+2)D` Minkowski spacetime (`redMetric`, `diag(+1, -1, -1)`):

1. **Relativistic $\gamma^2$ & Red Spread:** For a worldline boosted by rational velocity $\beta = a/c$ from a `QuadraticTriple` $(a, b, c)$ with $a^2 + b^2 = c^2$:
   $$c_{\text{Red}} = \frac{1}{1 - \beta^2} = \gamma^2, \qquad s_{\text{Red}} = -\frac{\beta^2}{1 - \beta^2} = -\gamma^2\beta^2.$$
   For the canonical $(3, 4, 5)$ boost ($\beta = 3/5$), `crossBetween redMetric` yields `25 : 16` ($\gamma^2 = (5/4)^2$) and `spreadBetween redMetric` yields `-9 : 16`, with $25/16 + (-9/16) = 1$ and no square roots anywhere.
2. **Minkowski Twin Paradox (`A_Red < 0`):** Consider an outbound-and-return worldline triangle `(0, 0) -> (5, 3) -> (10, 0)` under `redMetric`. Both legs have quadrance $Q_1 = Q_2 = 5^2 - 3^2 = 16$ ($\tau_{\text{out}} + \tau_{\text{back}} = 8$), while the inertial stay-at-home leg has $Q_3 = 10^2 = 100$ ($\tau_{\text{stay}} = 10 > 8$). Because the triangle is non-collinear in Minkowski signature, `triangleQuadrea redMetric` flips sign to `-3600 < 0`—expressing the reversed twin proper-time inequality purely polynomially—while the Red Spread Law still holds on all three vertices.
3. **Einstein Velocity Addition = Red Triple Spread Law:** Collinear velocities satisfy `prfTripleSpreadBlueAndRedUniversal`: composing $\beta_1 = 3/5$ and $\beta_2 = 3/5$ gives $\beta_{12} = (3/5 + 3/5)/(1 + 9/25) = 15/17$, whose Red spread $-225/64$ closes `isTripleSpreadClosed` (`(-9/16, -9/16, -225/64)`) to `0` without $\tanh$ or rapidity logarithms. Meanwhile non-collinear boosts generate a non-zero timelike Wigner–Thomas precession component (`prfWignerThomasPrecession`), and $\mathbb{D}\otimes\mathbb{D}$ embeds Euclidean `AntisymForm` quaternion units (`prfQuaternionFromDihedronTensor`).

```idris
public export
0 prfSpecialRelativityViaRationalTrig :
  (let e0   = vec3Box 1 0 0
       wB   = vec3Box 90 54 0
       sBst = spreadBetween redMetric e0 wB
       cBst = crossBetween  redMetric e0 wB
       wOut = vec2Box 5 3
       wEnd = vec2Box 10 0
       q1   = metricQuadrance redMetric wOut
       q2   = metricQuadrance redMetric wEnd
       q3   = metricQuadrance redMetric (subM wEnd wOut)
       aTw  = triangleQuadrea redMetric wOut wEnd
       (s1, s2, s3) = triangleSpreads redMetric wOut wEnd
       qLaw = MkProportion aTw (4 * q1 * q2 * q3)
       sV12 = MkProportion (-225) 64
   in (sBst == MkProportion (-9) 16) &&
      (cBst == MkProportion 25 16) &&
      (aTw == (-3600)) &&
      (MkProportion s1.propNum (s1.propDen * q1) == qLaw) &&
      (MkProportion s2.propNum (s2.propDen * q2) == qLaw) &&
      (MkProportion s3.propNum (s3.propDen * q3) == qLaw) &&
      isTripleSpreadClosed sBst sBst sV12) = True
prfSpecialRelativityViaRationalTrig = Refl
```

---

## 3. Intrinsic Rational Regge Curvature (General Relativity) & Blind Dynamics

In simplicial General Relativity (Regge calculus), curvature is intrinsic to edge quadrances rather than a global flat coordinate chart:
- `spreadFromQuadrances` extracts triangle spreads directly from local tick/optical quadrances `(Q1, Q2, Q3)` induced by causal `loadMaxel` interaction load and `StreamSkip` time dilation in `FinScSpace.Dynamics`.
- **Why Triple-Spread closure alone is insufficient for vertex curvature:** Both a curved regular tetrahedron corner (three equilateral triangles of $Q = 1$, $3 \times 60^\circ = 180^\circ$) and a flat Euclidean plane (three isosceles $1\text{-}1\text{-}3$ triangles, $3 \times 120^\circ = 360^\circ$) have apex spread `3 : 4` and satisfy `isTripleSpreadClosed (3:4) (3:4) (3:4) == True`!
- Forming the $3\times 3$ intrinsic scaled vertex Gram matrix `gramFromEdgeQuadrances` and evaluating its exact determinant `detSymMaxel3` separates the curvature regimes polynomially (`+4 > 0` for a positively curved tetrahedron tip, `0` for flat Euclidean space, `-32 < 0` for a negatively curved hyperbolic saddle) with zero $\arccos$ or square roots.

At the architectural boundary, `FinScSpace.Dynamics` imports only `Geometry.Affine` (never `Geometry.Projective`), ensuring blind local evolution depends strictly on translation-covariant site/edge `Maxel` differences while `FinSc-Lens` applies `Geometry.Projective` frames and spread readouts externally.

```idris
public export
0 prfReggeVertexCurvatureRegimes :
  (let sTet  = spreadFromQuadrances 1 1 1
       sFlat = spreadFromQuadrances 1 1 3
       edgeQ = \qSpoke, qBase =>
                 the (Maxel BoxInt (Fin 4) (Fin 4) SymForm) $
                   fromListMaxel
                     [ (FZ, FS FZ, qSpoke), (FZ, FS (FS FZ), qSpoke), (FZ, FS (FS (FS FZ)), qSpoke)
                     , (FS FZ, FS (FS FZ), qBase), (FS FZ, FS (FS (FS FZ)), qBase), (FS (FS FZ), FS (FS (FS FZ)), qBase)
                     ]
       dTet  = detSymMaxel3 (gramFromEdgeQuadrances (edgeQ 1 1))
       dFlat = detSymMaxel3 (gramFromEdgeQuadrances (edgeQ 1 3))
       dSad  = detSymMaxel3 (gramFromEdgeQuadrances (edgeQ 1 4))
   in (sTet == MkProportion 3 4) &&
      (sFlat == MkProportion 3 4) &&
      isTripleSpreadClosed sTet sTet sTet &&
      (dTet == MkBoxInt 4) &&
      (dFlat == MkBoxInt 0) &&
      (dSad == MkBoxInt (-32))) = True
prfReggeVertexCurvatureRegimes = Refl
```

---

## 4. Chromogeometry, Metric Rotors, Wigner–Thomas Precession & $\mathbb{D}\otimes\mathbb{D}$ Quaternions

The compiled suite below verifies all static Layer 2 Chromogeometry, Blue/Red `Rotor` composition laws, 5-way `CausalLorentzType` classification, Wigner–Thomas precession antisymmetry, and `AntisymForm` quaternion identities (migrated directly from the top-level suite so Layer 2 owns its full geometric verification):

```idris
public export
spreadLawHolds : Ord k => Maxel BoxInt k k SymForm -> (v1, v2 : Box BoxInt k) -> Bool
spreadLawHolds g v1 v2 =
  let gm   = gramMaxel2 g v1 v2
      q1   = lookupMaxel FZ FZ gm
      q2   = lookupMaxel (FS FZ) (FS FZ) gm
      q3   = metricQuadrance g (subM v2 v1)
      (s1, s2, s3) = triangleSpreads g v1 v2
      quad = MkProportion (triangleQuadrea g v1 v2) (4 * q1 * q2 * q3)
      per  = \s, q => MkProportion s.propNum (s.propDen * q)
  in (per s1 q1 == quad) && (per s2 q2 == quad) && (per s3 q3 == quad)

public export
checkSpaceGeometrySuite : Bool
checkSpaceGeometrySuite =
  let p1 = vec2Box 3 1; p2 = vec2Box 1 4
      aB = triangleQuadrea blueMetric   p1 p2
      aR = triangleQuadrea redMetric    p1 p2
      aG = triangleQuadrea greenMetric2 p1 p2
      chromoOk = (aB == 484) && (aB == negate aR) && (aB == negate aG) &&
                 spreadLawHolds blueMetric p1 p2 && spreadLawHolds greenMetric2 p1 p2
      obsV  = vec3Box 1 (-1) 2
      vBlue = vec3Box 3 (-2) 5
      mB1   = frameActionMaxel3 blueMetric 1 (vec3Box 1 0 0)
      mB2   = frameActionMaxel3 blueMetric 2 obsV
      mB12  = frameActionMaxel3 blueMetric 1 (vec3Box 3 1 3)
      nBlue = 4 + metricQuadrance blueMetric obsV
      blueOk = (composeMaxel mB2 mB1 == mB12) &&
               (actMaxelR mB2 (actMaxelR mB1 vBlue) == actMaxelR mB12 vBlue) &&
               (metricQuadrance blueMetric (actMaxelR mB2 vBlue) == nBlue * nBlue * metricQuadrance blueMetric vBlue)
      (MkQuadraticTriple gA gB gR) = pythGeneratorTriple 2
      wB   = actMaxelR (frameActionMaxel3 redMetric (gR + gB) (vec3Box 0 0 (negate gA))) (vec3Box 1 0 0)
      nB   = (gR + gB) * (gR + gB) + metricQuadrance redMetric (vec3Box 0 0 (negate gA))
      dA1  = dihedron2 3 0 0 (-1); dA2 = dihedron2 2 0 1 0
      mR1  = frameActionMaxel3 redMetric 2 (vec3Box 0 1 0)
      mR2  = frameActionMaxel3 redMetric 3 (vec3Box 0 0 (-1))
      mR12 = frameActionMaxel3 redMetric 6 (vec3Box 1 3 (-2))
      redOk = isQuadraticTriple (pythGeneratorTriple 2) && (wB == vec3Box 90 54 0) &&
              (MkProportion (lookupBox (FS FZ) wB) (lookupBox FZ wB) == MkProportion 3 5) &&
              (spreadBetween redMetric (vec3Box 1 0 0) wB == MkProportion (-9) 16) &&
              (metricQuadrance redMetric wB == nB * nB) && (composeMaxel mR2 mR1 == mR12)
      classes = map classifyDihedron2
                  [ dihedron2 2 1 0 0, dihedron2 2 0 0 (-1), dihedron2 3 2 0 2
                  , dihedron2 0 1 0 0, dihedron2 1 0 1 0 ]
      classOk = classes == [ EllipticSpatialRotation, HyperbolicLorentzBoost, ParabolicNullRotation
                           , InvolutionHalfTurn, SingularNullRotor ]
      p12 = composeMaxel dA1 dA2
      p21 = composeMaxel dA2 dA1
      t12 = lookupMaxel (FS FZ) FZ p12 - lookupMaxel FZ (FS FZ) p12
      t21 = lookupMaxel (FS FZ) FZ p21 - lookupMaxel FZ (FS FZ) p21
      wigOk = (t12 /= 0) && (t12 == negate t21)
      gi = toGeneralMaxel quatUnitI; gj = toGeneralMaxel quatUnitJ; gk = toGeneralMaxel quatUnitK
      mxlOk = (composeMaxel epsilonDihedronMaxel2 epsilonDihedronMaxel2 == emptyMaxel) &&
              (composeMaxel gi gj == gk) && isCanonicalMaxel quatUnitI
      lcNull = selfCaretHMSet (lightConeBoxHMSet 3 3)
      lcInt  = selfCaretHMSet (lightConeBoxHMSet 5 3)
      (nullPart, intPart) = partitionNullInteriorHMSet lcNull
      algOk  = (nullPart /= emptyHMSet) && (intPart /= emptyHMSet) &&
               (fst (partitionNullInteriorHMSet lcInt) == emptyHMSet) &&
               (scaleExponentsHMSet 2 (spreadZHMSet 2) == caretHMSet (spreadZHMSet 2) (wrapBox (scalarKeyHMSet 2)))
  in chromoOk && blueOk && redOk && classOk && wigOk && mxlOk && algOk
```
