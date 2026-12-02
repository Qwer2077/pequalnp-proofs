import Mathlib

open scoped BigOperators

namespace PEqualNP.Outside.L_gct_149

def digits (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem digits_step (n : ℕ) : digits n = n % 2 + digits (n / 2) := by
  by_cases h : n = 0
  · simp [h, digits]
  · conv_lhs => unfold digits; rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h]
    rfl

theorem add_carry (a b c : ℕ) (hc : c ≤ 1) :
    digits (a + b + c) ≤ digits a + digits b + c := by
  by_cases hz : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb, digits, Nat.digit_sum_le]
  · let r := a % 2 + b % 2 + c
    have hr : r / 2 ≤ 1 := by dsimp [r]; omega
    have hdiv : (a + b + c) / 2 = a / 2 + b / 2 + r / 2 := by
      dsimp [r]
      omega
    have hmod : (a + b + c) % 2 = r % 2 := by
      dsimp [r]
      omega
    have ih := add_carry (a / 2) (b / 2) (r / 2) hr
    rw [digits_step (a + b + c), digits_step a, digits_step b, hmod, hdiv]
    have hrem : r % 2 + r / 2 ≤ r := by omega
    dsimp only [r] at hrem
    omega
termination_by a + b
decreasing_by omega

theorem digits_add (a b : ℕ) : digits (a + b) ≤ digits a + digits b := by
  simpa using add_carry a b 0 (by decide)

theorem digits_double (n : ℕ) : digits (n * 2) = digits n := by
  rw [digits_step (n * 2)]
  simp

theorem digits_shift (a k : ℕ) : digits (a * 2 ^ k) = digits a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Nat.mul_assoc, digits_double, ih]

theorem digits_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    digits (∑ i ∈ S, f i) ≤ ∑ i ∈ S, digits (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [digits]
  | insert a S ha ih =>
    simpa only [Finset.sum_insert ha] using
      (digits_add (f a) (∑ i ∈ S, f i)).trans (Nat.add_le_add_left ih _)

end PEqualNP.Outside.L_gct_149

open PEqualNP.Outside.L_gct_149

theorem PEqualNP.Outside.L_gct_149 : (∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n) := by
  intro n a
  constructor
  · exact (digits_sum_le Finset.univ (fun j : Fin n => a j * 2 ^ (j : ℕ))).trans
      (Finset.sum_le_sum (fun j _ => by
        rw [digits_shift]
        exact Nat.digit_sum_le 2 (a j)))
  · rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    have hp : (2 : ℕ) ^ ((j : ℕ) + 1) ≤ 2 ^ n := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) j.isLt
    calc
      2 * (a j * 2 ^ (j : ℕ)) = a j * 2 ^ ((j : ℕ) + 1) := by rw [pow_succ]; ac_rfl
      _ ≤ a j * 2 ^ n := Nat.mul_le_mul_left _ hp

