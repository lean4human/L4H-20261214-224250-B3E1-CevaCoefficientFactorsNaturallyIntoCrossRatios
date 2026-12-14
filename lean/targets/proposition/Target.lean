import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ {m d : ℕ}, 1 ≤ d →
  ∀ (p : Fin (m + 3) → Fin (d + 1) → ℝ)
    (q : Fin (m + 3) → Fin d → Fin (d + 1) → ℝ),
    let P : Fin (m + 3) → Fin (d + 2) → ℝ := fun i => Fin.snoc (α := fun _ => ℝ) (p i) 1
    let Q : Fin (m + 3) → Fin d → Fin (d + 2) → ℝ :=
      fun i j => Fin.snoc (α := fun _ => ℝ) (q i j) 1
    let next := finRotate (m + 3)
    let bracket := fun (a b : Fin (d + 2) → ℝ) (frame : Fin d → Fin (d + 2) → ℝ) =>
      (Pi.basisFun ℝ (Fin (d + 2))).det (Matrix.vecCons a (Matrix.vecCons b frame))
    (∀ i, bracket (P i) (P (next i)) (Q (next i)) ≠ 0) →
    (∀ i, bracket (P i) (P (next i)) (Q i) ≠ 0) →
    let coefficient := fun (vertices : Fin (m + 3) → Fin (d + 2) → ℝ)
        (frames : Fin (m + 3) → Fin d → Fin (d + 2) → ℝ) =>
      ∏ i : Fin (m + 3),
        bracket (vertices i) (vertices (next i)) (frames (next i)) /
          bracket (vertices i) (vertices (next i)) (frames i)
    let pencil := fun (h : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ)
        (vertex : Fin (d + 2) → ℝ) (frame : Fin d → Fin (d + 2) → ℝ) =>
      let F := (Pi.basisFun ℝ (Fin (d + 2))).det.toMultilinearMap.toLinearMap
        (Matrix.vecCons 0 (Matrix.vecCons vertex frame)) 0
      h.prod F
    let O : ℝ × ℝ := (1, 0)
    let I : ℝ × ℝ := (0, 1)
    let det2 := fun (u v : ℝ × ℝ) => Matrix.det !![u.1, v.1; u.2, v.2]
    let crossRatio := fun (o a r s : ℝ × ℝ) =>
      (det2 o r * det2 a s) / (det2 a r * det2 o s)
    let projectiveCrossRatio := fun (o a r s : Projectivization ℝ (ℝ × ℝ)) =>
      crossRatio o.rep a.rep r.rep s.rep
    let predecessor := fun (vertices : Fin (m + 3) → Fin (d + 2) → ℝ)
        (frames : Fin (m + 3) → Fin d → Fin (d + 2) → ℝ)
        (h : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ) (i : Fin (m + 3)) =>
      let u := pencil h (vertices i) (frames i) (vertices (next.symm i))
      (u.1, -u.2)
    let successor := fun (vertices : Fin (m + 3) → Fin (d + 2) → ℝ)
        (frames : Fin (m + 3) → Fin d → Fin (d + 2) → ℝ)
        (h : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ) (i : Fin (m + 3)) =>
      pencil h (vertices i) (frames i) (vertices (next i))
    let factor := fun (vertices : Fin (m + 3) → Fin (d + 2) → ℝ)
        (frames : Fin (m + 3) → Fin d → Fin (d + 2) → ℝ)
        (h : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ) (i : Fin (m + 3)) =>
      crossRatio O I (predecessor vertices frames h i) (successor vertices frames h i)
    let retained := fun (vertices : Fin (m + 3) → Fin (d + 2) → ℝ)
        (frames : Fin (m + 3) → Fin d → Fin (d + 2) → ℝ)
        (h : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ) => by
      classical
      exact (Finset.univ : Finset (Fin (m + 3))).filter fun i =>
        let r := predecessor vertices frames h i
        let s := successor vertices frames h i
        det2 O I ≠ 0 ∧ det2 O r ≠ 0 ∧ det2 O s ≠ 0 ∧
          det2 I r ≠ 0 ∧ det2 I s ≠ 0 ∧ det2 r s ≠ 0
    let hInfinity : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last (d + 1))
    (coefficient P Q = ∏ i ∈ retained P Q hInfinity, factor P Q hInfinity i) ∧
      ∀ (h : (Fin (d + 2) → ℝ) →ₗ[ℝ] ℝ), (∀ i, h (P i) ≠ 0) →
        (∏ i ∈ retained P Q h, factor P Q h i) =
          (∏ i ∈ retained P Q hInfinity, factor P Q hInfinity i) ∧
        (∀ i : Fin (m + 3),
          Function.Surjective (pencil h (P i) (Q i)) ∧
          (factor P Q h i = 1 ↔ i ∉ retained P Q h) ∧
          let r := predecessor P Q h i
          let s := successor P Q h i
          ∃ (ho : O ≠ 0) (hi : I ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0),
            let zeroPoint := Projectivization.mk ℝ O ho
            let infinityPoint := Projectivization.mk ℝ I hi
            let R := Projectivization.mk ℝ r hr
            let S := Projectivization.mk ℝ s hs
            factor P Q h i = projectiveCrossRatio zeroPoint infinityPoint R S ∧
              (i ∈ retained P Q h ↔ zeroPoint ≠ infinityPoint ∧ zeroPoint ≠ R ∧
                zeroPoint ≠ S ∧ infinityPoint ≠ R ∧ infinityPoint ≠ S ∧ R ≠ S)) ∧
        ∀ (A : (Fin (d + 2) → ℝ) ≃ₗ[ℝ] (Fin (d + 2) → ℝ)) (i : Fin (m + 3)),
          let transportedP := A ∘ P
          let transportedQ := fun j => A ∘ Q j
          let transportedH := h.comp A.symm.toLinearMap
          (factor transportedP transportedQ transportedH i = factor P Q h i) ∧
            (i ∈ retained transportedP transportedQ transportedH ↔ i ∈ retained P Q h)
