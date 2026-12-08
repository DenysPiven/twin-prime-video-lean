/-
Formal check of the "Twin Prime Conjecture Proof" video argument.
Core Lean only (no Mathlib): paste this whole file into
https://live.lean-lang.org to check it in the browser, no install needed.

Structure:
  Part 1. The correct lemmas from the video (all proven).
  Part 2. The video's final step, stated as a general inference rule
          ("every finite sieve stage leaves survivors beyond any bound
           ⇒ the full sieve leaves survivors beyond any bound").
          We prove: IF that rule were valid, the twin prime conjecture follows.
  Part 3. We prove the rule is FALSE (explicit counterexample).
  Part 4. Concrete numbers: finite-sieve survivors that are not twin primes.
-/

def Prime' (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def TwinPrimeConjecture : Prop :=
  ∀ L, ∃ n, n ≥ L ∧ Prime' (6 * n - 1) ∧ Prime' (6 * n + 1)

/-! ## Part 1. Correct parts of the video -/

/-- Every prime above 3 is 6n ± 1. -/
theorem prime_mod_six (p : Nat) (hp : Prime' p) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := by
    intro h
    rcases hp.2 2 h with h | h <;> omega
  have h3' : ¬ 3 ∣ p := by
    intro h
    rcases hp.2 3 h with h | h <;> omega
  have a : ¬ p % 2 = 0 := fun e => h2 (Nat.dvd_of_mod_eq_zero e)
  have b : ¬ p % 3 = 0 := fun e => h3' (Nat.dvd_of_mod_eq_zero e)
  omega

/-- p = 5 kills index classes 1 and 4 (mod 5) (video: first hits at 4 and 6);
    p = 7 kills 1 and 6 (mod 7) (video: 6 and 8). -/
example : ∀ k, k < 5 → (5 ∣ 6 * (k + 1) - 1 ∨ 5 ∣ 6 * (k + 1) + 1 ↔ k + 1 = 1 ∨ k + 1 = 4) := by decide
example : ∀ k, k < 7 → (7 ∣ 6 * (k + 1) - 1 ∨ 7 ∣ 6 * (k + 1) + 1 ↔ k + 1 = 1 ∨ k + 1 = 6) := by decide

/-- Sieve "cover": d is a proper divisor (≥ 2) of 6n-1 or 6n+1. -/
def Cover (d n : Nat) : Prop :=
  2 ≤ d ∧ ((d ∣ 6 * n - 1 ∧ d < 6 * n - 1) ∨ (d ∣ 6 * n + 1 ∧ d < 6 * n + 1))

def fact : Nat → Nat
  | 0 => 1
  | m + 1 => (m + 1) * fact m

theorem fact_pos : ∀ m, 0 < fact m
  | 0 => by decide
  | m + 1 => Nat.mul_pos (Nat.succ_pos m) (fact_pos m)

theorem dvd_fact : ∀ m d, 1 ≤ d → d ≤ m → d ∣ fact m
  | 0, d, h1, h2 => by omega
  | m + 1, d, h1, h2 => by
    by_cases h : d = m + 1
    · subst h; exact ⟨fact m, rfl⟩
    · obtain ⟨k, hk⟩ := dvd_fact m d h1 (by omega)
      exact ⟨(m + 1) * k, by simp only [fact, hk]; rw [Nat.mul_left_comm]⟩

/-- Video's correct claim: every FINITE sieve stage (all d < m) leaves
    surviving indices beyond any bound L. -/
theorem finite_stage_survivors :
    ∀ m L, ∃ n, n ≥ L ∧ ∀ d, d < m → ¬ Cover d n := by
  intro m L
  refine ⟨fact m * (L + 1), ?_, ?_⟩
  · have := fact_pos m
    have : 1 * (L + 1) ≤ fact m * (L + 1) := Nat.mul_le_mul_right _ this
    omega
  · intro d hdm ⟨hd2, hc⟩
    have hf : d ∣ fact m := dvd_fact m d (by omega) (by omega)
    have h6 : d ∣ 6 * (fact m * (L + 1)) :=
      Nat.dvd_trans hf ⟨6 * (L + 1), by rw [Nat.mul_left_comm]⟩
    have hpos : 1 ≤ fact m * (L + 1) := Nat.mul_pos (fact_pos m) (Nat.succ_pos L)
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩
    · have := Nat.dvd_sub h6 h
      have e : 6 * (fact m * (L + 1)) - (6 * (fact m * (L + 1)) - 1) = 1 := by omega
      rw [e] at this
      have := Nat.le_of_dvd (by decide) this
      omega
    · have := Nat.dvd_sub h h6
      have e : 6 * (fact m * (L + 1)) + 1 - 6 * (fact m * (L + 1)) = 1 := by omega
      rw [e] at this
      have := Nat.le_of_dvd (by decide) this
      omega

/-- If NO d covers n (n ≥ 1), then 6n-1 and 6n+1 really are twin primes. -/
theorem uncovered_is_twin (n : Nat) (hn : 1 ≤ n) (h : ∀ d, ¬ Cover d n) :
    Prime' (6 * n - 1) ∧ Prime' (6 * n + 1) := by
  have key : ∀ x, 2 ≤ x → (∀ d, 2 ≤ d → d ∣ x → d < x → False) → Prime' x := by
    intro x hx hd
    refine ⟨hx, fun d hdx => ?_⟩
    rcases Nat.lt_or_ge d 2 with h1 | h1
    · rcases Nat.lt_or_ge d 1 with h0 | h0
      · have : d = 0 := by omega
        subst this
        have := Nat.eq_zero_of_zero_dvd hdx
        omega
      · left; omega
    · right
      have := Nat.le_of_dvd (by omega) hdx
      rcases Nat.lt_or_ge d x with h2 | h2
      · exact (hd d h1 hdx h2).elim
      · omega
  constructor
  · exact key _ (by omega) fun d h2 hd hlt => h d ⟨h2, Or.inl ⟨hd, hlt⟩⟩
  · exact key _ (by omega) fun d h2 hd hlt => h d ⟨h2, Or.inr ⟨hd, hlt⟩⟩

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
    This is exactly the recap: "no finite prime set gives 100% composites,
    a larger prime set will not work either, therefore no limit exists." -/
def VideoKeyStep : Prop :=
  ∀ cover : Nat → Nat → Prop,
    (∀ m L, ∃ n, n ≥ L ∧ ∀ d, d < m → ¬ cover d n) →
    (∀ L, ∃ n, n ≥ L ∧ ∀ d, ¬ cover d n)

/-- With the key step, the video's argument goes through. -/
theorem video_argument (key : VideoKeyStep) : TwinPrimeConjecture := by
  intro L
  obtain ⟨n, hnL, hn⟩ := key Cover finite_stage_survivors (L + 1)
  exact ⟨n, by omega, uncovered_is_twin n (by omega) hn⟩

/-! ## Part 3. The key step is false -/

/-- Counterexample: stage d removes only the single index d.
    Every finite stage leaves infinitely many survivors,
    yet after all stages nothing survives. -/
theorem video_key_step_false : ¬ VideoKeyStep := by
  intro key
  have premise : ∀ m L, ∃ n, n ≥ L ∧ ∀ d, d < m → ¬ (d = n) :=
    fun (m L : Nat) => ⟨m + L, by omega, fun (d : Nat) (hd : d < m) (e : d = m + L) => by omega⟩
  obtain ⟨n, _, hn⟩ := key (fun d n => d = n) premise 0
  exact hn n rfl

/-! ## Part 4. Survivors of a finite sieve that are not twin primes -/

-- n = 35 survives primes 5 and 7, but 6·35 - 1 = 209 = 11 · 19.
example : (209 % 5 ≠ 0 ∧ 209 % 7 ≠ 0 ∧ 211 % 5 ≠ 0 ∧ 211 % 7 ≠ 0) ∧ 209 = 11 * 19 := by decide

-- n = 60 survives all primes 5..17, but 6·60 + 1 = 361 = 19².
example : (∀ p ∈ [5, 7, 11, 13, 17], 359 % p ≠ 0 ∧ 361 % p ≠ 0) ∧ 361 = 19 * 19 := by decide

/-- The final missing statement. Lean cannot accept the video as a proof of this:
    the only route the video offers is `video_argument`, which needs
    `VideoKeyStep`, and `video_key_step_false` refutes it. -/
theorem twin_prime_conjecture : TwinPrimeConjecture := by
  sorry
