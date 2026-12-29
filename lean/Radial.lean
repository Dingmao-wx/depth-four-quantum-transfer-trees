import Tree
import Evolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The normalized adjacency matrix on all vertices and its two radial blocks. -/
noncomputable section
namespace Branch
open Matrix V

variable {ι : Type} [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

def rootDeg (u : ι) : ℂ := (Real.sqrt (G.degree u) : ℝ)

def normalized : Matrix ι ι ℂ := Matrix.of fun i j =>
  if G.Adj i j then (rootDeg G i)⁻¹ * (rootDeg G j)⁻¹ else 0

variable {q r s t : ℕ}

abbrev N (q r s t : ℕ) := normalized (tree q r s t)

def scaled (f : V q r s t → ℂ) (u : V q r s t) : ℂ := rootDeg (tree q r s t) u * f u

lemma posVal (u : V q r s t) : 0 < valency u := by cases u <;> simp [valency]

lemma nzRoot (u : V q r s t) : rootDeg (tree q r s t) u ≠ 0 := by
  unfold rootDeg
  rw [deg, Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr (by exact_mod_cast posVal u)).ne'

lemma action (f : V q r s t → ℂ) (u : V q r s t) :
    (N q r s t *ᵥ scaled f) u =
      rootDeg (tree q r s t) u * (around f u / valency u) := by
  have hsq : rootDeg (tree q r s t) u ^ 2 = (valency u : ℂ) := by
    unfold rootDeg
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), deg, Complex.ofReal_natCast]
  calc
    _ = (rootDeg (tree q r s t) u)⁻¹ *
        ∑ v, if (tree q r s t).Adj u v then f v else 0 := by
      rw [Finset.mul_sum]
      unfold mulVec dotProduct
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : (tree q r s t).Adj u v
      · simp only [N, normalized, of_apply, h, if_true, scaled]
        rw [mul_assoc, inv_mul_cancel_left₀ (nzRoot v)]
      · simp [N, normalized, h]
    _ = _ := by
      rw [neighbors, ← hsq]
      have := nzRoot u
      field_simp
      ring

def levels (a₀ b₀ c₀ x₀ y₀ z₀ w₀ : ℂ) : V q r s t → ℂ
  | a => a₀
  | b => b₀
  | c => c₀
  | x _ => x₀
  | y .. => y₀
  | z .. => z₀
  | w .. => w₀

def E (i j k : ℂ) : V q r s t → ℂ := scaled (levels i i 0 j 0 k 0)
def O (i j k : ℂ) : V q r s t → ℂ := scaled (levels 0 0 i 0 j 0 k)

def A (q : ℕ) : ℂ := 2 / (q + 2 : ℂ)
def B (r : ℕ) : ℂ := 1 / (r + 1 : ℂ)

lemma ne_add1 (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (Nat.succ_pos n).ne'
lemma ne_add2 (n : ℕ) : (n : ℂ) + 2 ≠ 0 := by
  exact_mod_cast (show n + 2 ≠ 0 by omega)

lemma actE (i j k : ℂ) :
    N q r s t *ᵥ E i j k =
    O (A q * i + (1 - A q) * j) (B s * j + (1 - B s) * k) k := by
  funext u
  unfold E O
  rw [action, scaled]
  cases u <;> simp [valency, around, levels, A, B, nzRoot] <;>
    field_simp [ne_add1, ne_add2]
  ring

lemma actO (i j k : ℂ) :
    N q r s t *ᵥ O i j k =
    E i (B r * i + (1 - B r) * j) (B t * j + (1 - B t) * k) := by
  funext u
  unfold E O
  rw [action, scaled]
  cases u <;> simp [valency, around, levels, B] <;>
    field_simp [ne_add1]

def basis [DecidableEq ι] (v : ι) : ι → ℂ := Pi.single v 1

lemma pairSum : (basis a + basis b : V q r s t → ℂ) = E 1 0 0 := by
  funext v
  cases v <;> simp [basis, Pi.single_apply, E, scaled, levels, rootDeg, deg, valency]

lemma pairDiff : N q r s t *ᵥ (basis a - basis b) = 0 := by
  have hd : (basis a - basis b : V q r s t → ℂ) = scaled (levels 1 (-1) 0 0 0 0 0) := by
    funext v
    cases v <;> simp [basis, Pi.single_apply, scaled, levels, rootDeg, deg, valency]
  rw [hd]
  funext u
  rw [action]
  cases u <;> simp [around, levels]

lemma Esub (i j k l m n d : ℂ) :
    (E i j k - d • E l m n : V q r s t → ℂ) = E (i-d*l) (j-d*m) (k-d*n) := by
  funext u
  cases u <;> simp [E, scaled, levels] <;> ring

lemma Ezero : (E 0 0 0 : V q r s t → ℂ) = 0 := by
  funext u
  cases u <;> simp [E, scaled, levels]

end Branch
