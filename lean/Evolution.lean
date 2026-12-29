import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module

/-! A three-frequency certificate for the matrix exponential. -/
noncomputable section
namespace Branch
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exp_on_vector (A : Matrix ι ι ℂ) (v : ι → ℂ) (z : ℂ)
    (h : A *ᵥ v = z • v) :
    NormedSpace.exp ℂ A *ᵥ v = Complex.exp z • v := by
  letI : SeminormedRing (Matrix ι ι ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let f : Matrix ι ι ℂ →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun B => B *ᵥ v
      map_add' := fun B C => add_mulVec B C v
      map_smul' := fun a B => smul_mulVec_assoc a B v }
  have hp (n : ℕ) : A ^ n *ᵥ v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  have H := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map f f.continuous_of_finiteDimensional
  rw [Complex.exp_eq_exp_ℂ]
  apply H.unique
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v using 1
  funext n
  simp only [Function.comp_apply, map_smul, show f (A ^ n) = z ^ n • v from hp n,
    smul_smul, smul_eq_mul]

def walk (M : Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ℂ ((-Complex.I * (τ : ℂ)) • (1 - M))

def resonant (τ : ℝ) (d : ℂ) : Prop := Complex.exp (τ * d * Complex.I) = -1

variable {M : Matrix ι ι ℂ} {τ : ℝ} {v : ι → ℂ} {d : ℂ}

theorem on_mode (h : M *ᵥ v = d • v) (hτ : resonant τ 1) :
    walk M τ *ᵥ v = (-Complex.exp (τ * d * Complex.I)) • v := by
  have hm : ((-Complex.I * (τ : ℂ)) • (1 - M)) *ᵥ v =
      (τ * d * Complex.I - τ * 1 * Complex.I) • v := by
    rw [smul_mulVec_assoc, sub_mulVec, one_mulVec, h]
    module
  unfold walk
  rw [exp_on_vector _ _ _ hm, Complex.exp_sub, show Complex.exp _ = -1 from hτ, div_neg, div_one]

def shift (M : Matrix ι ι ℂ) (z : ℂ) (v : ι → ℂ) : ι → ℂ :=
  M *ᵥ M *ᵥ v - z • v

omit [DecidableEq ι] in
lemma shift_comm (M : Matrix ι ι ℂ) (z w : ℂ) (v : ι → ℂ) :
    shift M z (shift M w v) = shift M w (shift M z v) := by
  simp only [shift, mulVec_sub, mulVec_smul]
  module

lemma fixed_mode (hτ : resonant τ 1) (hd : resonant τ d)
    (h : shift M (d^2) v = 0) : walk M τ *ᵥ v = v := by
  have h2 := sub_eq_zero.mp h
  have hn : d ≠ 0 := by
    intro e
    norm_num [resonant, e] at hd
  have plus : M *ᵥ (M *ᵥ v + d • v) = d • (M *ᵥ v + d • v) := by
    rw [mulVec_add, mulVec_smul, h2]
    module
  have minus : M *ᵥ (M *ᵥ v - d • v) = (-d) • (M *ᵥ v - d • v) := by
    rw [mulVec_sub, mulVec_smul, h2]
    module
  have p := on_mode plus hτ
  have m := on_mode minus hτ
  unfold resonant at hd
  rw [hd, neg_neg, one_smul, mulVec_add, mulVec_smul] at p
  rw [mul_neg, neg_mul, Complex.exp_neg, hd, inv_neg, inv_one, neg_neg, one_smul,
    mulVec_sub, mulVec_smul] at m
  apply smul_right_injective (ι → ℂ) (show (2:ℂ) * d ≠ 0 from mul_ne_zero two_ne_zero hn)
  change (2 * d) • (walk M τ *ᵥ v) = (2 * d) • v
  calc
    _ = (walk M τ *ᵥ M *ᵥ v + d • (walk M τ *ᵥ v)) -
        (walk M τ *ᵥ M *ᵥ v - d • (walk M τ *ᵥ v)) := by module
    _ = _ := by rw [p, m]; module

lemma fixed_split {z w : ℂ} (hz : z ≠ w)
    (h₁ : walk M τ *ᵥ shift M z v = shift M z v)
    (h₂ : walk M τ *ᵥ shift M w v = shift M w v) :
    walk M τ *ᵥ v = v := by
  have h : shift M w v - shift M z v = (z - w) • v := by unfold shift; module
  apply smul_right_injective (ι → ℂ) (sub_ne_zero.mpr hz)
  change (z - w) • (walk M τ *ᵥ v) = (z - w) • v
  rw [← mulVec_smul, ← h, mulVec_sub, h₁, h₂]

theorem fixed_three {u w : ℂ} (hτ : resonant τ 1) (hu : resonant τ u)
    (hw : resonant τ w) (h1 : (1:ℂ)^2 ≠ u^2) (h2 : (1:ℂ)^2 ≠ w^2)
    (h3 : u^2 ≠ w^2)
    (h : shift M (1^2) (shift M (u^2) (shift M (w^2) v)) = 0) :
    walk M τ *ᵥ v = v := by
  apply fixed_split h3
  · apply fixed_split h2
    · apply fixed_mode hτ hw
      rw [shift_comm M (w^2) (1^2), shift_comm M (w^2) (u^2), h]
    · apply fixed_mode hτ hτ
      rw [shift_comm M (w^2) (u^2), h]
  · apply fixed_split h1
    · apply fixed_mode hτ hu
      rw [shift_comm M (u^2) (1^2), h]
    · exact fixed_mode hτ hτ h
end Branch
