# FinSc-Space-Wiki

**Literate Idris 2 specifications and `QTT 0` proofs for [`FinSc-Space`](../FinSc-Space).**

## Pages

- [`SpaceSterlingSpec.md`](Library/Wiki/SpaceSterlingSpec.md) — Overview of `FinSc-Space` and full Sterling Definition Audit (Recognition + Equality across every `data`/`record` type).
- [`SpaceGeometrySpec.md`](Library/Wiki/SpaceGeometrySpec.md) — Literate walkthrough and `QTT 0 Refl` proofs covering Rational Chromogeometry, the Triple Quad Formula, the Spread/Cross/Triple Spread Laws, Special Relativity (`redMetric` Twin Paradox, $\gamma^2$, Einstein velocity addition, Wigner–Thomas precession, $SO(3;\mathbb{Q})$ vs. $SO(1,2;\mathbb{Q})$ Dihedrons), and intrinsic Regge discrete curvature (`detSymMaxel3`).
- [`SpaceDynamicsSpec.md`](Library/Wiki/SpaceDynamicsSpec.md) — Literate walkthrough and `QTT 0 Refl` proofs covering frame-blind local quadratic exchange (`EvolutionState`, `DynamicsParams`, `loadMaxel`, Bresenham `throttleMaxel`), zero-tag 5-shape `Configuration` packing, and closed linear `App1` universe handles.

## Building & Running

```bash
cd FinSc-Space-Wiki
idris2 --build FinSc-Space-Wiki.ipkg
./build/exec/finsc-space-wiki
```

## License

Released under the MIT License.
