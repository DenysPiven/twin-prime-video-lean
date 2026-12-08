/-
Numbers to play with. Plain Lean, no Mathlib, runs in the browser:
paste this file into https://live.lean-lang.org and edit the `#eval` lines.

Notation follows the video: index k stands for the pair (6k-1, 6k+1).
Prime p "covers" k when p divides 6k-1 or 6k+1 and is not that number itself
(the video's K alpha / K beta classes with b ≥ 1).
-/

def isPrime (n : Nat) : Bool :=
  n ≥ 2 && (List.range (n.sqrt + 1)).all fun d => d < 2 || n % d != 0

/-- Primes from 5 to P: the video's set S_P. -/
def S (P : Nat) : List Nat := (List.range (P + 1)).filter fun p => p ≥ 5 && isPrime p

def covers (p k : Nat) : Bool :=
  ((6 * k - 1) % p == 0 && 6 * k - 1 != p) || ((6 * k + 1) % p == 0 && 6 * k + 1 != p)

/-- k is "missing" for the set S_P: no prime in the set covers it. -/
def missing (P k : Nat) : Bool := (S P).all fun p => !covers p k

def isTwin (k : Nat) : Bool := isPrime (6 * k - 1) && isPrime (6 * k + 1)

def period (P : Nat) : Nat := (S P).foldl (· * ·) 1

/-- Indices 1..n that are missing for S_P. -/
def missingUpTo (P n : Nat) : List Nat := (List.range (n + 1)).filter fun k => k ≥ 1 && missing P k

/-! ### 1. Missing indices that are not twin primes

For the set 5..17, list the missing indices up to 150 that are NOT twin pairs,
with the pair itself. Each of them is covered by a later prime. -/

#eval (missingUpTo 17 150).filter (!isTwin ·) |>.map fun k => (k, 6 * k - 1, 6 * k + 1)

/-! ### 2. One full period

(P, period, missing indices in one period, how many of those are real twin pairs) -/

def periodRow (P : Nat) : Nat × Nat × Nat × Nat :=
  let ms := missingUpTo P (period P)
  (P, period P, ms.length, (ms.filter isTwin).length)

#eval [5, 7, 11, 13, 17].map periodRow

/-! ### 3. The safe window

Below index q²/6, where q is the next prime after P, "missing" really does mean
"twin prime". That window is tiny compared with the period.

(P, safe window q²/6, period) -/

def nextPrime (P : Nat) : Nat := Id.run do
  let mut q := P + 1
  while !isPrime q do q := q + 1
  return q

#eval [5, 7, 11, 13, 17, 19, 23, 29, 31].map fun P => (P, nextPrime P ^ 2 / 6, period P)

/-! ### 4. Who covers a given index?

`coveredBy k` lists the primes that cover index k. Empty list = twin pair.
Index 60 is missing for 5..17, and is covered only by 19. -/

def coveredBy (k : Nat) : List Nat :=
  (S (6 * k + 1)).filter fun p => covers p k

#eval coveredBy 60    -- [19]         361 = 19 · 19
#eval coveredBy 35    -- [11, 19]     209 = 11 · 19
#eval coveredBy 5     -- []           (29, 31) is a twin pair
