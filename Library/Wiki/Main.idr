module Wiki.Main

import Wiki.SpaceSterlingSpec
import Wiki.SpaceGeometrySpec

%default total

main : IO ()
main = do
  putStrLn "========================================================"
  putStrLn "  FINSC-SPACE GEOMETRY & STERLING WIKI SUITE            "
  putStrLn "========================================================"
  putStrLn "  [SpaceSterlingSpec]  All FinSc-Space Sterling definitions verified at QTT 0."
  putStrLn "  [SpaceGeometrySpec]  Triple Quad, Spread Law, SR & Regge QTT 0 proofs verified."
  putStrLn "✨ ALL FINSC-SPACE SPECIFICATIONS & STERLING AUDITS PASSED ✨"
