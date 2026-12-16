-- trureturing-ref: b5952303cdc6f5840895b98a111764c9cb90be3f
import Target
import D5.S3.Geometry.Projective.CevaCrossRatio

open CevaCrossRatio
open private CevaCrossRatio.FourDistinct CevaCrossRatio.crossRatio CevaCrossRatio.det2 CevaCrossRatio.reflect from D5.S3.Geometry.Projective.CevaCrossRatio

theorem wishpool_solution : wishpool_target_prop := by
  intro m d hd p q P Q next bracketSlot hnum hden
  have h := affine_ceva_eq_prod_crossRatios hd p q hnum hden
  dsimp only [P, Q, next, bracketSlot] at h ⊢
  unfold cevaCoefficient crossRatioVertices vertexFactor reflectedPredecessor
    projectedSuccessor pencilMap frameCovector bracket projectiveCrossRatio
    lineZero lineInfinity CevaCrossRatio.FourDistinct CevaCrossRatio.crossRatio
    CevaCrossRatio.det2 CevaCrossRatio.reflect at h
  dsimp only at h ⊢
  convert! h using 20
