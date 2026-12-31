import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Set.Finite.Basic

def librandiRev (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

def librandiTest (x : ℕ) : Prop :=
  let y := x + librandiRev x
  (Nat.digits 10 y).reverse = Nat.digits 10 y

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 12200160415121876738 < Nat.fib k → librandiTest (Nat.fib k) → 300000 < k
