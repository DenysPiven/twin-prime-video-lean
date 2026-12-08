/-
Formal check of the "Twin Prime Conjecture Proof" video argument (Mathlib version).

  Part 1. The correct lemmas from the video (all proven).
  Part 2. The video's final step as a general inference rule.
          IF that rule were valid, the twin prime conjecture would follow.
  Part 3. The rule is FALSE (explicit counterexample).
  Part 4. Concrete numbers: finite-sieve survivors that are not twin primes.
  Part 5. The conjecture itself, stated exactly as in
          google-deepmind/formal-conjectures (`Wikipedia/TwinPrimes.lean`) — left as `sorry`.
-/
import Mathlib

namespace TwinPrimeVideo

/-! ## Part 1. Correct parts of the video -/

/-- Every prime above 3 is 6n ± 1. -/
theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have h3' : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  omega

/-- Each prime p ≥ 5 kills exactly two index classes mod p:
    6n ≡ 1 or 6n ≡ -1 (mod p) holds exactly for n = 6⁻¹ or n = -6⁻¹,
    and these two classes are different (video: "K alpha" and "K beta"). -/
theorem two_classes {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (∀ n : ZMod p, (6 * n = 1 ∨ 6 * n = -1) ↔ (n = 6⁻¹ ∨ n = -6⁻¹)) ∧
      (6⁻¹ : ZMod p) ≠ -6⁻¹ := by
  have := Fact.mk hp
  have h6 : (6 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 6 := by
      rw [← ZMod.natCast_eq_zero_iff]; exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) this
    interval_cases p <;> norm_num at *
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]; exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) this
    omega
  refine ⟨fun n => ⟨?_, ?_⟩, ?_⟩
  · rintro (h | h)
    · exact Or.inl (eq_inv_of_mul_eq_one_right h)
    · right
      have : 6 * (-n) = 1 := by rw [mul_neg, h, neg_neg]
      rw [← eq_inv_of_mul_eq_one_right this, neg_neg]
  · rintro (h | h)
    · left; rw [h, mul_inv_cancel₀ h6]
    · right; rw [h, mul_neg, mul_inv_cancel₀ h6]
  · intro h
    have : (2 : ZMod p) * 6⁻¹ = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h2 h'
    · exact inv_ne_zero h6 h'

/-- Chinese remainder in action: over one period 5·7 = 35, exactly
    3·5 = 15 indices survive the primes 5 and 7 (video: ratio 3/5 · 5/7).
    Index n here stands for the pair (6n+5, 6n+7) = (6(n+1)-1, 6(n+1)+1). -/
example : ((Finset.range 35).filter fun n =>
    ¬ 5 ∣ 6 * n + 5 ∧ ¬ 5 ∣ 6 * n + 7 ∧ ¬ 7 ∣ 6 * n + 5 ∧ ¬ 7 ∣ 6 * n + 7).card = 15 := by
  decide

/-- Sieve "cover": d is a proper divisor (≥ 2) of 6n-1 or 6n+1. -/
def Cover (d n : ℕ) : Prop :=
  2 ≤ d ∧ ((d ∣ 6 * n - 1 ∧ d < 6 * n - 1) ∨ (d ∣ 6 * n + 1 ∧ d < 6 * n + 1))

/-- Every positive multiple of m! survives sieve stage m (all d < m):
    6n is divisible by every d < m, so 6n ± 1 is divisible by none of them. -/
theorem multiple_of_factorial_survives (m t : ℕ) (ht : 1 ≤ t) :
    ∀ d, d < m → ¬ Cover d (m.factorial * t) := by
  have hf := Nat.factorial_pos m
  rintro d hdm ⟨hd2, hc⟩
  have h6 : d ∣ 6 * (m.factorial * t) :=
    Dvd.dvd.mul_left (Dvd.dvd.mul_right (Nat.dvd_factorial (by omega) hdm.le) _) _
  have hpos : 1 ≤ m.factorial * t := Nat.mul_pos hf ht
  have h1 : d ∣ 1 := by
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩
    · have := Nat.dvd_sub h6 h
      rwa [show 6 * (m.factorial * t) - (6 * (m.factorial * t) - 1) = 1 by omega] at this
    · have := Nat.dvd_sub h h6
      rwa [show 6 * (m.factorial * t) + 1 - 6 * (m.factorial * t) = 1 by omega] at this
  have := Nat.le_of_dvd one_pos h1
  omega

/-- Video's correct claim: every FINITE sieve stage (all d < m) leaves
    surviving indices beyond any bound L.
    (Paper: "E < 1 for every finite prime set".) -/
theorem finite_stage_survivors :
    ∀ m L, ∃ n, n ≥ L ∧ ∀ d, d < m → ¬ Cover d n := by
  intro m L
  have hf := Nat.factorial_pos m
  exact ⟨m.factorial * (L + 1), by nlinarith, multiple_of_factorial_survives m (L + 1) (by omega)⟩

/-- If NO d covers n (n ≥ 1), then 6n-1 and 6n+1 really are twin primes. -/
theorem uncovered_is_twin (n : ℕ) (hn : 1 ≤ n) (h : ∀ d, ¬ Cover d n) :
    (6 * n - 1).Prime ∧ (6 * n + 1).Prime := by
  have key : ∀ x, 2 ≤ x → (∀ d, 2 ≤ d → d ∣ x → d < x → False) → x.Prime := by
    intro x hx hd
    refine Nat.prime_def.mpr ⟨hx, fun d hdx => ?_⟩
    rcases Nat.lt_or_ge d 2 with h1 | h1
    · interval_cases d
      · simp at hdx; omega
      · left; rfl
    · right
      have := Nat.le_of_dvd (by omega) hdx
      rcases Nat.lt_or_ge d x with h2 | h2
      · exact (hd d h1 hdx h2).elim
      · omega
  exact ⟨key _ (by omega) fun d h2 hd hlt => h d ⟨h2, Or.inl ⟨hd, hlt⟩⟩,
    key _ (by omega) fun d h2 hd hlt => h d ⟨h2, Or.inr ⟨hd, hlt⟩⟩⟩

/-! ## Part 2. The video's final step as an inference rule -/

/-
  >>> THE GAP <<<

  Video, 21:47 – 22:08: "no finite prime set gives 100% composites,
  a larger prime set will not work either, therefore no limit exists."

  Written as a rule, this is `VideoKeyStep` below. Part 3 proves the rule
  is false, so the video's proof does not go through.
-/

/-- "If every finite stage of a sieve leaves survivors beyond every bound,
    then the complete sieve leaves survivors beyond every bound."
    This is the recap: "no finite prime set gives 100% composites,
    a larger prime set will not work either, therefore no limit exists." -/
def VideoKeyStep : Prop :=
  ∀ cover : ℕ → ℕ → Prop,
    (∀ m L, ∃ n, n ≥ L ∧ ∀ d, d < m → ¬ cover d n) →
    (∀ L, ∃ n, n ≥ L ∧ ∀ d, ¬ cover d n)

/-- With the key step, the video's argument goes through and yields the
    conjecture in exactly the formal-conjectures form. -/
theorem video_argument (key : VideoKeyStep) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨n, hnL, hn⟩ := key Cover finite_stage_survivors (L + 1)
  obtain ⟨h1, h2⟩ := uncovered_is_twin n (by omega) hn
  refine ⟨6 * n - 1, ⟨h1, ?_⟩, by omega⟩
  rwa [show 6 * n - 1 + 2 = 6 * n + 1 by omega]

/-! ## Part 3. The key step is false -/

/-- Counterexample: stage d removes only the single index d.
    Every finite stage leaves infinitely many survivors,
    yet after all stages nothing survives. -/
theorem video_key_step_false : ¬ VideoKeyStep := by
  intro key
  obtain ⟨n, _, hn⟩ := key (fun d n => d = n)
    (fun m L => ⟨m + L, by omega, fun d hd e => by omega⟩) 0
  exact hn n rfl

/-! ## Part 4. Survivors of a finite sieve that are not twin primes -/

-- n = 35 survives primes 5 and 7, but 6·35 - 1 = 209 = 11 · 19.
example : (∀ p ∈ [5, 7], ¬ p ∣ 209 ∧ ¬ p ∣ 211) ∧ ¬ (209).Prime := by
  refine ⟨by decide, ?_⟩; norm_num

-- n = 60 survives all primes 5..17, but 6·60 + 1 = 361 = 19².
example : (∀ p ∈ [5, 7, 11, 13, 17], ¬ p ∣ 359 ∧ ¬ p ∣ 361) ∧ ¬ (361).Prime := by
  refine ⟨by decide, ?_⟩; norm_num

/-- Video 21:47: "even at the first of the repeating congruent patterns, there is
    a six coprime index where twin primes exist."

    FALSE in general: at EVERY sieve stage m, beyond EVERY bound L, there is a
    surviving ("missing") index n that is NOT a twin pair, because 6n + 1 is a
    perfect square. So a missing index proves nothing about twin primes: the
    square (6a+1)² simply has no small factor, and a later prime will cover it. -/
theorem finite_stage_false_survivors :
    ∀ m L, ∃ n, n ≥ L ∧ (∀ d, d < m → ¬ Cover d n) ∧ ¬ (6 * n + 1).Prime := by
  intro m L
  have hf := Nat.factorial_pos m
  -- a = m!(L+1),  n = a(6a+2),  6n+1 = (6a+1)²
  refine ⟨m.factorial * ((L + 1) * (6 * (m.factorial * (L + 1)) + 2)),
    Nat.le_trans (Nat.le_trans (by omega : L ≤ (L + 1) * 1) (Nat.mul_le_mul_left _ (by omega)))
      (Nat.le_mul_of_pos_left _ hf),
    multiple_of_factorial_survives m _ (Nat.mul_pos (by omega) (by omega)), ?_⟩
  have e : 6 * (m.factorial * ((L + 1) * (6 * (m.factorial * (L + 1)) + 2))) + 1
      = (6 * (m.factorial * (L + 1)) + 1) * (6 * (m.factorial * (L + 1)) + 1) := by ring
  rw [e]
  have : 1 ≤ m.factorial * (L + 1) := Nat.mul_pos hf (by omega)
  exact Nat.not_prime_mul (by omega) (by omega)

/-! ## Part 5. The conjecture itself (still open) -/

/-- Same statement as `TwinPrimes.twin_primes` in google-deepmind/formal-conjectures
    (tagged `research open`). The video offers only `video_argument`, which needs
    `VideoKeyStep`, refuted by `video_key_step_false`. -/
theorem twin_primes : {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  sorry

end TwinPrimeVideo

#print axioms TwinPrimeVideo.finite_stage_survivors
#print axioms TwinPrimeVideo.two_classes
#print axioms TwinPrimeVideo.finite_stage_false_survivors
#print axioms TwinPrimeVideo.video_argument
#print axioms TwinPrimeVideo.video_key_step_false
#print axioms TwinPrimeVideo.twin_primes
