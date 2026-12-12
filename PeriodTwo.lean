import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

/-!
OEIS A176187, https://oeis.org/A176187
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The cycle 618 ↔ 1236 has least period two. The starting value 309 enters
this cycle in one step. The preimage construction proves unboundedness
of the set of starts of least eventual period two.
-/
namespace PeriodTwo

noncomputable def f (n : ℕ) : ℕ := orderOf (2 : ZMod (2 * n + 1))

theorem forward : f 618 = 1236 := by
  unfold f
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · decide +kernel
  intro p hp hd
  have h : p = 2 ∨ p = 3 ∨ p = 103 := by
    rw [show 1236 = 2 * 2 * 3 * 103 by rfl, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul] at hd
    rcases hd with ((h | h) | h) | h <;> first
      | left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
      | right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
      | right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem backward : f 1236 = 618 := by
  unfold f
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · decide +kernel
  intro p hp hd
  have h : p = 2 ∨ p = 3 ∨ p = 103 := by
    rw [show 618 = 2 * 3 * 103 by rfl, hp.dvd_mul, hp.dvd_mul] at hd
    rcases hd with (h | h) | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
  rcases h with rfl | rfl | rfl <;> decide +kernel

def HasPeriod (x p : ℕ) : Prop :=
  ∃ N : ℕ, ∀ m ≥ N, f^[m + p] x = f^[m] x

def ExactTwo (x : ℕ) : Prop := HasPeriod x 2 ∧ ¬ HasPeriod x 1

theorem cycle : ExactTwo 618 := by
  constructor
  · refine ⟨0, fun m _ => ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, forward,
      Function.iterate_one, backward]
  · rintro ⟨N, h⟩
    have ev (k : ℕ) : f^[2*k] 618 = 618 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_succ_apply,
          forward, Function.iterate_one, backward, ih]
    have eq := h (2*N) (by omega)
    rw [Function.iterate_succ_apply', ev, forward] at eq
    contradiction

theorem liftCycle {x : ℕ} (h : ExactTwo (f x)) : ExactTwo x := by
  obtain ⟨⟨N, h⟩, hn⟩ := h
  constructor
  · refine ⟨N+1, ?_⟩
    rintro (_ | m) hm
    · omega
    rw [show m+1+2 = m+2+1 by omega, Function.iterate_succ_apply,
      Function.iterate_succ_apply f m x]
    exact h m (by omega)
  · rintro ⟨M, hm⟩
    apply hn
    refine ⟨M, fun m hM => ?_⟩
    simpa only [← Function.iterate_succ_apply] using hm (m+1) (by omega)

theorem example309 : ExactTwo 309 := by
  have h : f 309 = 618 := by
    unfold f
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · decide +kernel
    intro p hp hd
    have h : p = 2 ∨ p = 3 ∨ p = 103 := by
      rw [show 618 = 2 * 3 * 103 by rfl, hp.dvd_mul, hp.dvd_mul] at hd
      rcases hd with (h | h) | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
      · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
    rcases h with rfl | rfl | rfl <;> decide +kernel
  apply liftCycle
  rw [h]
  exact cycle

/-- The order of two modulo 2^(k+1) - 1 is exactly k+1. -/
theorem preimage (k : ℕ) (hk : 3 ≤ k) : f (2^k - 1) = k+1 := by
  let m := 2 * (2^k - 1) + 1
  have big : 2^3 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
  have hm : 2^k < m := by unfold m; omega
  have : NeZero m := ⟨by omega⟩
  change orderOf (2 : ZMod m) = k+1
  apply (orderOf_eq_iff (by omega : 0 < k + 1)).2
  constructor
  · have e : 2^(k+1) = m+1 := by rw [pow_succ]; unfold m; omega
    have c := congrArg (fun z : ℕ => (z : ZMod m)) e
    simpa [ZMod.natCast_self] using c
  · intro j hj pos eq
    have lt : 2^j < m := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : j ≤ k)) hm
    have one : 1 < (2:ℕ)^j := Nat.one_lt_pow (by omega) (by decide)
    have c : ((2^j : ℕ) : ZMod m) = ((1:ℕ) : ZMod m) := by simpa using eq
    have v := congrArg ZMod.val c
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt (by omega : 1 < m)] at v
    omega

/-- There are arbitrarily large inputs of least eventual period two. -/
theorem unbounded_two (B : ℕ) : ∃ n : ℕ, B < n ∧ ExactTwo n := by
  suffices ∃ n : ℕ, B + 4 ≤ n ∧ ExactTwo n by
    obtain ⟨n, hn, h⟩ := this
    exact ⟨n, by omega, h⟩
  induction B with
  | zero => exact ⟨618, by decide, cycle⟩
  | succ B ih =>
    obtain ⟨n, hn, h⟩ := ih
    have grow (k : ℕ) (hk : 3 ≤ k) : k + 3 ≤ 2^k := by
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k _ ih => rw [pow_succ]; omega
    refine ⟨2^(n-1) - 1, ?_, liftCycle ?_⟩
    · have := grow (n-1) (by omega)
      omega
    · rw [preimage (n-1) (by omega), Nat.sub_add_cancel (by omega)]
      exact h

end PeriodTwo
#print axioms PeriodTwo.example309
#print axioms PeriodTwo.unbounded_two
