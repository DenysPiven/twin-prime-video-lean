# Twin Prime Video: a Lean 4 check

A machine-checked review of the argument in the video
[Twin Prime Conjecture Proof](https://www.youtube.com/watch?v=V-xD1NReWZo)
and the paper linked in its description.

**Result.** Every lemma in the argument is correct and Lean accepts it. The last
step is not: it does not compile, and as a general rule it is provably false. The
conjecture stays open.

You do not need to know Lean to follow this page. Lean is only the referee: each
claim below links to the line where it is checked.

## What is correct

| Claim (video / paper) | Lean |
|---|---|
| Primes above 3 are 6n ± 1 (2:08, §1.1) | [`prime_mod_six`](lean/TwinPrimeVideo.lean#L19) |
| Each prime p ≥ 5 covers exactly two index classes mod p, K alpha and K beta, and they differ (7:24, §2.2) | [`two_classes`](lean/TwinPrimeVideo.lean#L30) |
| For a finite prime set S the missing ratio M = ∏ (p−2)/p is positive, so E = 1 − M < 1 and S alone never covers every k ≥ l (20:26, §2.2.4) | [`finite_stage_survivors`](lean/TwinPrimeVideo.lean#L93) |
| If **no** number at all divides 6k−1 or 6k+1, the pair is a twin prime pair | [`uncovered_is_twin`](lean/TwinPrimeVideo.lean#L100) |

## Where it breaks

Because E < 1 for every finite prime set, the pattern is said to stay incomplete
"even over all primes", so a limit to the twin primes cannot exist.

- **Video:** 21:47 – 22:08, the recap.
- **Paper:** page 7, the paragraph right after equation (2.25). Everything up to
  "E < 1 for all p_j" is correct. The break is the next step: that the requirement
  still cannot be met when S includes infinitely many primes. Equation (2.24) itself
  says M trends to 0, so E trends to 1. The abstract states the same thing: the limit
  of the ratio is 1, "therefore" the requirement cannot be met. A limit equal to 1 is
  exactly the case that does not exclude full coverage.

Two different statements are being treated as one:

1. **Proven:** for every prime set S there is an index k ≥ l that S does not cover.
2. **Needed:** there is an index k ≥ l that no prime covers.

In (1) the index depends on S. Take a bigger set and the old index may get covered,
while a new one, somewhere else, is missing. Nothing forces a single index to stay
missing forever. A twin prime limit l does not need one prime set to cover
everything. It only needs each k ≥ l to be covered by *some* prime, and that prime
can be different, and larger, for each k.

The same thing in sets: let U(S) be the indices ≥ l missing for S. Then
U(5) ⊇ U(5,7) ⊇ U(5,7,11) ⊇ … and every U(S) is infinite. The twin prime indices
are what is left in **all** of them at once. Infinite nested sets can have an empty
intersection: {1,2,3,…} ⊇ {2,3,4,…} ⊇ {3,4,5,…} ⊇ … are all infinite and nothing
lies in every one.

In Lean the gap is one line:

- [`FailingStep.lean` line 163](lean/FailingStep.lean#L163) and [line 172](lean/FailingStep.lean#L172).
  The argument written out in full. Lean rejects only the lines marked `>>> GAP <<<`:
  it has "no divisor below a bound covers k" and needs "no divisor covers k".
- [`VideoKeyStep`](lean/TwinPrimeVideo.lean#L133) states the missing step as a rule, and
  [`video_key_step_false`](lean/TwinPrimeVideo.lean#L154) proves the rule is false.

## Three checks you can do by hand

**1. Index 60.** For the set 5, 7, 11, 13, 17 the covered classes are
k ≡ 1, 4 (mod 5); 1, 6 (mod 7); 2, 9 (mod 11); 2, 11 (mod 13); 3, 14 (mod 17).
Index 60 gives remainders 0, 4, 5, 8, 9, so it is missing. But the pair is
(359, 361) and 361 = 19 × 19. The next prime covers it: K19 beta = 19b + 3, b = 3.
Up to index 150 the same set has six such missing non-twins: 60, 73, 98, 117, 140, 142.
In one full period (85,085 indices) 22,278 are missing and only 4,635 of them are
twin pairs. Run [`Explore.lean`](lean/Explore.lean) to reproduce and change the numbers.

**2. It happens at every stage, beyond every bound.** Take any prime set up to P
and any bound L. Let a be a multiple of every number up to P, with a ≥ L, and put
k = a(6a + 2). Then 6k is a multiple of every prime in the set, so k is missing.
But 6k + 1 = (6a + 1)², never prime. So "missing for S" can never by itself mean
"twin prime", for any S. Lean: [`finite_stage_false_survivors`](lean/TwinPrimeVideo.lean#L177).

**3. The mirror test.** Run the same argument on the single number k instead of the
pair (6k−1, 6k+1). Prime p now covers one class, k ≡ 0 (mod p). The pattern still
repeats with period ∏ p, the missing ratio is M = ∏ (p−1)/p > 0, and E < 1 for
every finite set. The same final step then says: no set of primes covers every k,
so infinitely many k ≥ 2 are divisible by no prime. That is absurd. Every step
before the last is the same as in the video, so the last step is the broken one.
Lean: [`Mirror.lean`](lean/Mirror.lean).

## Questions from the comment thread

**Where does P²/6 come from? It is not in the construction.**
Right, it describes what the tables leave out. With primes 5..P the tables contain
every composite that has a prime factor ≤ P. A composite they miss has only factors
larger than P, and the smallest such number is q², where q is the next prime. So
below index q²/6 a missing k really is a twin pair. Above it, it may not be (index
60 is 19² itself: 361 = 6·60 + 1).

**The pattern is proven for every set, so the next set fails too. Why is that not enough?**
Each set fails to cover everything, true. But it fails at a *different* index each
time. See statements (1) and (2) above, and check 2.

**Every factor (p−2)/p is below 1, so M never reaches 0, even with infinitely many primes.**
For every finite set, yes. For all primes together the product is 0 (it shrinks
like 1/(log P)²), so E = 1 in the limit. A limit of numbers below 1 can equal 1.
Also, the Quotient Remainder criterion "residues / modulus must be 1" needs a
modulus. A finite set has one, the period ∏ p. The set of all primes has no period,
so the criterion does not apply to it. The mirror test shows this concretely.

**Does density 0 mean finitely many?**
No. The primes have density 0 and are infinite. Density 0 settles nothing.

## What a repair has to prove

> For every L there is a prime set 5..P and an index k ≥ L that is missing for it
> **and lies below q²/6**.

[`twin_primes_iff_sqrt_sieve`](lean/SqrtSieve.lean#L42) proves that this statement is
equivalent to the twin prime conjecture. So there is no small patch: a repaired
argument must contain a full proof of the conjecture.

Why the ratio M does not finish it: M is exact over one full period, and the period
is enormous next to the window where missing means twin.

| Primes up to P | Safe window q²/6 | Period |
|---|---|---|
| 5 | 8 | 5 |
| 11 | 28 | 385 |
| 17 | 60 | 85,085 |
| 23 | 140 | 37,182,145 |
| 31 | 228 | 33,426,748,355 |

Knowing that a fraction M of a period is missing says nothing about which part of
the period. To count missing indices inside the window you need inclusion–exclusion
over all products of primes in S, and the rounding errors (2^|S| terms) add up to
more than the main term. Controlling that error is the subject of sieve theory.

## Where to go from here

The video rebuilds the sieve of Eratosthenes–Legendre for twin primes, and its ratio
∏ (p−2)/p is the local factor of the Hardy–Littlewood twin prime constant. This is
the standard starting point, and what is known from there:

- **Brun (1919).** Controls the error well enough for an *upper* bound: at most
  C·x/(log x)² twin primes below x, so the sum of their reciprocals converges.
- **Chen (1973).** Infinitely many primes p with p + 2 prime or a product of two primes.
- **Zhang (2013), Maynard, Polymath8b.** Infinitely many prime pairs with gap ≤ 246.
- **Parity problem (Selberg).** A sieve that only uses how many multiples of d lie in
  a range cannot tell numbers with an odd number of prime factors from those with an
  even number. So no argument built only from residue-class counts, as this one is,
  can produce twin primes. Some extra input is needed.

Realistic next steps with the same machinery:

1. Make the window count precise for small P by hand, to see the error term appear.
2. Read a proof of Brun's theorem. It starts from the same K alpha / K beta classes
   and shows what the residue pattern can and cannot deliver.
3. Then Maynard's "Small gaps between primes", the current frontier.

Good references: Tao's blog notes on sieve theory and the parity problem;
Friedlander–Iwaniec, *Opera de Cribro*.

## Files

All Lean sources are in [`lean/`](lean). The root holds only this README and the
Lake project files (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`).

| File | Content | Status |
|---|---|---|
| [`TwinPrimeVideo.lean`](lean/TwinPrimeVideo.lean) | The argument, step by step: correct lemmas, the final step as `VideoKeyStep`, its refutation, false survivors, the open conjecture (`sorry`) | builds |
| [`FailingStep.lean`](lean/FailingStep.lean) | The full argument with no `sorry`, self-contained: paste it into the browser as is | fails on purpose, 2 errors |
| [`Mirror.lean`](lean/Mirror.lean) | The mirror test | builds |
| [`SqrtSieve.lean`](lean/SqrtSieve.lean) | The repair target is equivalent to the conjecture | builds |
| [`Explore.lean`](lean/Explore.lean) | Runnable numbers: missing indices, periods, windows, who covers k | builds |
| [`TwinPrimeVideoCore.lean`](lean/TwinPrimeVideoCore.lean) | Main file again in plain Lean, no Mathlib | builds |

The only `sorry` is the open conjecture. Every other theorem depends only on Lean's
standard axioms `propext`, `Classical.choice`, `Quot.sound` (see the `#print axioms`
lines).

## Run it

**In the browser, no install.** Open [live.lean-lang.org](https://live.lean-lang.org),
paste a file, wait for the check. Start with [`Explore.lean`](lean/Explore.lean): the
results show in the right panel when the cursor is on an `#eval` line. Change 17 to
19, or 60 to any index. Then paste [`FailingStep.lean`](lean/FailingStep.lean): everything is accepted except the
two `>>> GAP <<<` lines at the bottom, underlined in red. Every file here can be
pasted on its own. No red underline means Lean accepted it.

**Locally.**

1. Install [VS Code](https://code.visualstudio.com) and its **Lean 4** extension
   (it installs Lean for you).
2. Clone and build:
   ```bash
   git clone https://github.com/DenysPiven/twin-prime-video-lean.git
   cd twin-prime-video-lean
   lake exe cache get
   lake build
   ```
   `lake exe cache get` downloads prebuilt Mathlib. Without it the build takes hours.
3. See the gap:
   ```bash
   lake env lean lean/FailingStep.lean
   ```

## Learning Lean

- [Natural Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4): proofs about ℕ in the browser. The best first hour.
- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/): real mathematics with Mathlib, including number theory.
- [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/): the language itself.
- [Lean Zulip](https://leanprover.zulipchat.com), stream `#new members`: beginner questions get answered fast.

## Submitting a proof

The conjecture is stated in Lean 4 in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
and listed at [lefttosolve.com/p/TwinPrimes.twin_primes](https://lefttosolve.com/p/TwinPrimes.twin_primes).
[`twin_primes`](lean/TwinPrimeVideo.lean#L197) here is the same statement. Replace its
`sorry` with a proof that `lake build` accepts and the proof is correct, with no
peer review needed.
