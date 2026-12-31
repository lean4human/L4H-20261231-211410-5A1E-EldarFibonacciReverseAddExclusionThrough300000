-- Pure Init kernel checker for 5A1E (Fibonacci reverse-add exclusion through k = 300000)

def mod4 : Nat := 10000
def mod26 : Nat := 100000000000000000000000000
def prec34 : Nat := 10000000000000000000000000000000000
def prec35 : Nat := 100000000000000000000000000000000000
def shift9 : Nat := 1000000000
def shift31 : Nat := 10000000000000000000000000000000

def revAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, x, acc => revAux n (x / 10) (acc * 10 + x % 10)

structure FibState where
  amod : Nat
  bmod : Nat
  alo : Nat
  ahi : Nat
  blo : Nat
  bhi : Nat
  e : Nat
deriving BEq, DecidableEq

def initState : FibState :=
  { amod := 0, bmod := 1, alo := 0, ahi := 0, blo := 1, bhi := 1, e := 0 }

def stepState (st : FibState) : FibState :=
  let cmod := (st.amod + st.bmod) % mod26
  let clo := st.alo + st.blo
  let chi := st.ahi + st.bhi
  match Nat.ble prec35 clo with
  | true =>
    { amod := st.bmod
      bmod := cmod
      alo := st.blo / 10
      ahi := (st.bhi + 9) / 10
      blo := clo / 10
      bhi := (chi + 9) / 10
      e := st.e + 1 }
  | false =>
    { amod := st.bmod
      bmod := cmod
      alo := st.blo
      ahi := st.bhi
      blo := clo
      bhi := chi
      e := st.e }

def checkWith (L modL bmod t : Nat) : Bool :=
  let rb := revAux L bmod 0
  let rt := revAux L t 0
  let bot := (bmod + rt) % modL
  let rbot := revAux L bot 0
  let s := t + rb
  let caseA :=
    match Nat.ble modL s with
    | true => false
    | false =>
      match Nat.beq rbot s with
      | true => true
      | false => Nat.beq rbot (s + 1)
  let caseB :=
    match Nat.ble modL (s + 1) with
    | false => false
    | true =>
      match Nat.beq rbot (s / 10) with
      | true => true
      | false => Nat.beq rbot ((s + 1) / 10)
  match caseA with
  | true => false
  | false =>
    match caseB with
    | true => false
    | false => true

def checkFast4 (st : FibState) : Bool :=
  let tlo4 := st.blo / shift31
  let thi4 := st.bhi / shift31
  match Nat.beq tlo4 thi4 with
  | false => false
  | true => checkWith 4 mod4 (st.bmod % mod4) tlo4

def checkFull26 (st : FibState) : Bool :=
  let tlo := st.blo / shift9
  let thi := st.bhi / shift9
  match Nat.beq tlo thi with
  | true => checkWith 26 mod26 st.bmod tlo
  | false =>
    match Nat.beq (tlo + 1) thi with
    | false => false
    | true =>
      match checkWith 26 mod26 st.bmod tlo with
      | false => false
      | true => checkWith 26 mod26 st.bmod thi

def checkState (st : FibState) : Bool :=
  match Nat.ble prec34 st.blo with
  | false => false
  | true =>
    match Nat.ble st.blo st.bhi with
    | false => false
    | true =>
      match Nat.ble prec35 st.bhi with
      | true => false
      | false =>
        match checkFast4 st with
        | true => true
        | false => checkFull26 st

def iterStep : Nat → FibState → FibState
  | 0, st => st
  | n + 1, st => iterStep n (stepState st)

def runCheck : Nat → FibState → Option FibState
  | 0, st => some st
  | n + 1, st =>
    match checkState st with
    | false => none
    | true => runCheck n (stepState st)

theorem runCheck_add (a b : Nat) (st st1 st2 : FibState)
    (h1 : runCheck a st = some st1) (h2 : runCheck b st1 = some st2) :
    runCheck (a + b) st = some st2 := by
  induction a generalizing st with
  | zero =>
    simp only [runCheck, Nat.zero_add] at h1 ⊢
    cases h1
    exact h2
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [runCheck] at h1 ⊢
    cases hc : checkState st with
    | false => rw [hc] at h1; cases h1
    | true =>
      rw [hc] at h1
      exact ih (stepState st) h1
