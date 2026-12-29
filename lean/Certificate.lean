import Radial
import Mathlib.Tactic.LinearCombination

/-! Matching the two coefficients suffices to transfer between the leaves. -/
noncomputable section
namespace Branch
open Matrix V
variable {q r s t : ℕ}

def traceTerm (a b c d : ℂ) := a*(1-b) + c*(1-d) + b*(1-c)
def detTerm (a b c d : ℂ) := a*(1-b)*c*(1-d)

private lemma collapse (a b c d U W : ℂ)
    (hs : U + W = traceTerm a b c d) (hp : U * W = detTerm a b c d) :
    (a*(a-W) + (1-a)*(b*a) - U*(a-W) = a*b*c*d) ∧
    (b*(a*(a-W) + (1-a)*(b*a)) + (1-b)*(c*(b*a)) - U*(b*a) = a*b*c*d) := by
  unfold traceTerm at hs
  unfold detTerm at hp
  constructor
  · linear_combination -a * hs + hp
  · linear_combination -(b*a) * hs

theorem annihilate (U W : ℂ)
    (hs : U + W = traceTerm (A q) (B r) (B s) (B t))
    (hp : U * W = detTerm (A q) (B r) (B s) (B t)) :
    shift (N q r s t) (1^2) (shift (N q r s t) U (shift (N q r s t) W (E 1 0 0))) = 0 := by
  obtain ⟨e,f⟩ := collapse _ _ _ _ _ _ hs hp
  have h : shift (N q r s t) U (shift (N q r s t) W (E 1 0 0)) =
      E (A q*B r*B s*B t) (A q*B r*B s*B t) (A q*B r*B s*B t) := by
    simp only [shift, actE, actO, Esub, mul_zero, zero_mul, mul_one, add_zero,
      zero_add, sub_zero, e, f]
    ring_nf
  rw [h]
  simp only [shift, actE, actO, Esub]
  rw [← Ezero]
  ring_nf

theorem certificate (τ : ℝ) (u w : ℂ)
    (hτ : resonant τ 1) (hu : resonant τ u) (hw : resonant τ w)
    (h1 : (1:ℂ)^2 ≠ u^2) (h2 : (1:ℂ)^2 ≠ w^2) (h3 : u^2 ≠ w^2)
    (hs : u^2 + w^2 = traceTerm (A q) (B r) (B s) (B t))
    (hp : u^2 * w^2 = detTerm (A q) (B r) (B s) (B t)) :
    walk (N q r s t) τ *ᵥ basis a = basis b := by
  have sum : walk (N q r s t) τ *ᵥ (basis a + basis b) = basis a + basis b := by
    rw [pairSum]
    exact fixed_three hτ hu hw h1 h2 h3 (annihilate _ _ hs hp)
  have diff := on_mode (M := N q r s t) (d := 0) (v := basis a - basis b)
    (by rw [pairDiff, zero_smul]) hτ
  simp only [mul_zero, zero_mul, Complex.exp_zero, neg_smul, one_smul] at diff
  apply smul_right_injective (V q r s t → ℂ) (show (2 : ℂ) ≠ 0 by norm_num)
  change (2:ℂ) • (walk (N q r s t) τ *ᵥ basis a) = (2:ℂ) • basis b
  calc
    _ = walk (N q r s t) τ *ᵥ (basis a + basis b) +
        walk (N q r s t) τ *ᵥ (basis a - basis b) := by rw [mulVec_add, mulVec_sub]; module
    _ = _ := by rw [sum, diff]; module

theorem amplitude {τ : ℝ} (h : walk (N q r s t) τ *ᵥ basis a = basis b) :
    ‖walk (N q r s t) τ b a‖ = 1 := by
  have e := congrFun h b
  simp [basis, mulVec_single] at e
  rw [e, norm_one]

end Branch
