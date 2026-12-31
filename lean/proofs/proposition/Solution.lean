import Target
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Ring
import P5A1E.Check
import P5A1E.S01
import P5A1E.S02
import P5A1E.S03
import P5A1E.S04
import P5A1E.S05
import P5A1E.S06
import P5A1E.S07
import P5A1E.S08
import P5A1E.S09
import P5A1E.S10

private lemma ble_true_le {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.ble_eq.mp h

private lemma ble_false_lt {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have : Nat.ble a b = true := Nat.ble_eq.mpr (by omega)
  rw [this] at h
  cases h

private lemma beq_true_eq {a b : ℕ} (h : Nat.beq a b = true) : a = b :=
  Nat.beq_eq.mp h

private lemma ofDigits_append_10 (l₁ l₂ : List ℕ) :
    Nat.ofDigits 10 (l₁ ++ l₂) = Nat.ofDigits 10 l₁ + 10 ^ l₁.length * Nat.ofDigits 10 l₂ := by
  induction l₁ with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
    simp only [List.cons_append, Nat.ofDigits, List.length_cons, ih, Nat.cast_id]
    ring

private lemma ofDigits_lt_pow_10 (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
    simp only [Nat.ofDigits, List.length_cons, pow_succ', Nat.cast_id]
    have hd : d < 10 := hl d (List.mem_cons_self ..)
    have hlt : Nat.ofDigits 10 l < 10 ^ l.length :=
      ih (fun x hx => hl x (List.mem_cons_of_mem d hx))
    omega

private lemma ofDigits_take_10 (l : List ℕ) (hl : ∀ d ∈ l, d < 10) (L : ℕ) (hL : L ≤ l.length) :
    Nat.ofDigits 10 l % 10 ^ L = Nat.ofDigits 10 (l.take L) := by
  have hsplit : l = l.take L ++ l.drop L := (List.take_append_drop L l).symm
  have hlen : (l.take L).length = L := List.length_take_of_le hL
  have hlt : Nat.ofDigits 10 (l.take L) < 10 ^ L := by
    have := ofDigits_lt_pow_10 (l.take L) (fun d hd => hl d (List.mem_of_mem_take hd))
    rwa [hlen] at this
  conv_lhs => rw [hsplit, ofDigits_append_10, hlen]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma ofDigits_drop_10 (l : List ℕ) (hl : ∀ d ∈ l, d < 10) (k : ℕ) (hk : k ≤ l.length) :
    Nat.ofDigits 10 l / 10 ^ k = Nat.ofDigits 10 (l.drop k) := by
  have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  have hlen : (l.take k).length = k := List.length_take_of_le hk
  have hlt : Nat.ofDigits 10 (l.take k) < 10 ^ k := by
    have := ofDigits_lt_pow_10 (l.take k) (fun d hd => hl d (List.mem_of_mem_take hd))
    rwa [hlen] at this
  have hpos : 0 < 10 ^ k := by positivity
  conv_lhs => rw [hsplit, ofDigits_append_10, hlen]
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]

private lemma digits_len_of_bounds (x D : ℕ) (hD : 1 ≤ D) (hlo : 10 ^ (D - 1) ≤ x) (hhi : x < 10 ^ D) :
    (Nat.digits 10 x).length = D := by
  have hx0 : x ≠ 0 := by
    have : 0 < 10 ^ (D - 1) := by positivity
    omega
  have hlt : x < 10 ^ (Nat.digits 10 x).length := by
    have h1 := ofDigits_lt_pow_10 (Nat.digits 10 x) (fun d hd => Nat.digits_lt_base (by decide) hd)
    rwa [Nat.ofDigits_digits] at h1
  have hge : 10 ^ ((Nat.digits 10 x).length - 1) ≤ x := by
    have hne : Nat.digits 10 x ≠ [] := by
      intro h; simp [Nat.digits_eq_nil_iff_eq_zero] at h; exact hx0 h
    have hlast : (Nat.digits 10 x).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 hx0
    have hsplit : Nat.digits 10 x = (Nat.digits 10 x).dropLast ++ [(Nat.digits 10 x).getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    have hval : x = Nat.ofDigits 10 (Nat.digits 10 x) := (Nat.ofDigits_digits 10 x).symm
    rw [hsplit, ofDigits_append_10] at hval
    simp only [Nat.ofDigits, mul_zero, add_zero, List.length_dropLast, Nat.cast_id] at hval
    calc 10 ^ ((Nat.digits 10 x).length - 1)
        ≤ 10 ^ ((Nat.digits 10 x).length - 1) * (Nat.digits 10 x).getLast hne :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ Nat.ofDigits 10 (Nat.digits 10 x).dropLast +
            10 ^ ((Nat.digits 10 x).length - 1) * (Nat.digits 10 x).getLast hne := Nat.le_add_left ..
      _ = x := hval.symm
  have h1 : D - 1 < (Nat.digits 10 x).length := by
    by_contra h
    have hle : (Nat.digits 10 x).length ≤ D - 1 := by omega
    have : 10 ^ (Nat.digits 10 x).length ≤ 10 ^ (D - 1) := Nat.pow_le_pow_right (by decide) hle
    omega
  have h2 : (Nat.digits 10 x).length - 1 < D := by
    by_contra h
    have hle : D ≤ (Nat.digits 10 x).length - 1 := by omega
    have : 10 ^ D ≤ 10 ^ ((Nat.digits 10 x).length - 1) := Nat.pow_le_pow_right (by decide) hle
    omega
  omega

private lemma revAux_eq_ofDigits_reverse (n : ℕ) :
    ∀ (acc : ℕ) (l : List ℕ), (∀ d ∈ l, d < 10) → l.length = n →
      revAux n (Nat.ofDigits 10 l) acc = acc * 10 ^ n + Nat.ofDigits 10 l.reverse := by
  induction n with
  | zero =>
    intro acc l _ hlen
    cases l with
    | nil => simp [revAux]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro acc l hl hlen
    cases l with
    | nil => simp at hlen
    | cons d l' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hd : d < 10 := hl d (List.mem_cons_self ..)
      have hl' : ∀ x ∈ l', x < 10 := fun x hx => hl x (List.mem_cons_of_mem d hx)
      have hdiv : Nat.ofDigits 10 (d :: l') / 10 = Nat.ofDigits 10 l' := by
        simp only [Nat.ofDigits, Nat.cast_id]
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hd, zero_add]
      have hmod : Nat.ofDigits 10 (d :: l') % 10 = d := by
        simp only [Nat.ofDigits, Nat.cast_id]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      simp only [revAux, hdiv, hmod]
      rw [ih (acc * 10 + d) l' hl' hlen]
      simp only [List.reverse_cons, ofDigits_append_10, List.length_reverse, hlen,
        Nat.ofDigits, mul_zero, add_zero, Nat.cast_id]
      ring

private lemma reverse_take_eq_drop_reverse {α : Type*} (l : List α) (L : ℕ) (hL : L ≤ l.length) :
    l.reverse.take L = (l.drop (l.length - L)).reverse := by
  have hsplit : l = l.take (l.length - L) ++ l.drop (l.length - L) :=
    (List.take_append_drop (l.length - L) l).symm
  conv_lhs => rw [hsplit, List.reverse_append]
  have hlen : (l.drop (l.length - L)).reverse.length = L := by
    rw [List.length_reverse, List.length_drop]; omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private lemma reverse_drop_eq_take_reverse {α : Type*} (l : List α) (L : ℕ) (_hL : L ≤ l.length) :
    l.reverse.drop (l.length - L) = (l.take L).reverse := by
  have hsplit : l = l.take L ++ l.drop L := (List.take_append_drop L l).symm
  have hlen : (l.drop L).reverse.length = l.length - L := by
    rw [List.length_reverse, List.length_drop]
  calc l.reverse.drop (l.length - L)
      = ((l.take L ++ l.drop L).reverse).drop (l.length - L) := by rw [← hsplit]
    _ = ((l.drop L).reverse ++ (l.take L).reverse).drop (l.length - L) := by rw [List.reverse_append]
    _ = (l.take L).reverse := by
        rw [List.drop_append_of_le_length (le_of_eq hlen.symm), ← hlen,
            List.drop_eq_nil_of_le (le_refl _), List.nil_append]

private lemma checkWith_sound (L D x : ℕ) (hL1 : 1 ≤ L) (hLD : L ≤ D)
    (hlo : 10 ^ (D - 1) ≤ x) (hhi : x < 10 ^ D)
    (hchk : checkWith L (10 ^ L) (x % 10 ^ L) (x / 10 ^ (D - L)) = true) :
    ¬ librandiTest x := by
  intro hpal
  set ds := Nat.digits 10 x
  have hds_lt : ∀ d ∈ ds, d < 10 := fun d hd => Nat.digits_lt_base (by decide) hd
  have hds_len : ds.length = D := digits_len_of_bounds x D (by omega) hlo hhi
  have hx_eq : Nat.ofDigits 10 ds = x := Nat.ofDigits_digits 10 x
  have hrev_lt : ∀ d ∈ ds.reverse, d < 10 := fun d hd => hds_lt d (List.mem_reverse.mp hd)
  have hb_eq : x % 10 ^ L = Nat.ofDigits 10 (ds.take L) := by
    rw [← hx_eq]; exact ofDigits_take_10 ds hds_lt L (by omega)
  have ht_eq : x / 10 ^ (D - L) = Nat.ofDigits 10 (ds.drop (D - L)) := by
    rw [← hx_eq]; exact ofDigits_drop_10 ds hds_lt (D - L) (by omega)
  have hrb : revAux L (x % 10 ^ L) 0 = Nat.ofDigits 10 (ds.take L).reverse := by
    rw [hb_eq, revAux_eq_ofDigits_reverse L 0 (ds.take L)
      (fun d hd => hds_lt d (List.mem_of_mem_take hd)) (List.length_take_of_le (by omega))]
    simp
  have hrt : revAux L (x / 10 ^ (D - L)) 0 = Nat.ofDigits 10 (ds.drop (D - L)).reverse := by
    rw [ht_eq, revAux_eq_ofDigits_reverse L 0 (ds.drop (D - L))
      (fun d hd => hds_lt d (List.mem_of_mem_drop hd)) (by rw [List.length_drop, hds_len]; omega)]
    simp
  have hrev_mod : librandiRev x % 10 ^ L = revAux L (x / 10 ^ (D - L)) 0 := by
    unfold librandiRev
    rw [ofDigits_take_10 ds.reverse hrev_lt L (by rw [List.length_reverse]; omega),
        reverse_take_eq_drop_reverse ds L (by omega), hds_len, hrt]
  have hrev_div : librandiRev x / 10 ^ (D - L) = revAux L (x % 10 ^ L) 0 := by
    unfold librandiRev
    rw [ofDigits_drop_10 ds.reverse hrev_lt (D - L) (by rw [List.length_reverse]; omega),
        ← hds_len, reverse_drop_eq_take_reverse ds L (by omega), hrb]
  have hrev_bound : librandiRev x < 10 ^ D := by
    unfold librandiRev
    have := ofDigits_lt_pow_10 ds.reverse hrev_lt
    rwa [List.length_reverse, hds_len] at this
  set y := x + librandiRev x
  set rb := revAux L (x % 10 ^ L) 0
  set rt := revAux L (x / 10 ^ (D - L)) 0
  set t := x / 10 ^ (D - L)
  set bot := (x % 10 ^ L + rt) % 10 ^ L
  set rbot := revAux L bot 0
  set s := t + rb
  have hy_mod : y % 10 ^ L = bot := by
    change (x + librandiRev x) % 10 ^ L = (x % 10 ^ L + rt) % 10 ^ L
    rw [Nat.add_mod, hrev_mod]
  have hy_lo : s * 10 ^ (D - L) ≤ y := by
    have h1 : t * 10 ^ (D - L) ≤ x := Nat.div_mul_le_self x _
    have h2 : rb * 10 ^ (D - L) ≤ librandiRev x := by
      rw [← hrev_div]; exact Nat.div_mul_le_self _ _
    simp only [y, s, Nat.add_mul]; omega
  have hy_hi : y < (s + 2) * 10 ^ (D - L) := by
    have hpos : 0 < 10 ^ (D - L) := by positivity
    have h1 : x < (t + 1) * 10 ^ (D - L) := by
      have hdm := Nat.div_add_mod x (10 ^ (D - L))
      have hml := Nat.mod_lt x hpos
      have : t * 10 ^ (D - L) + x % 10 ^ (D - L) = x := by
        simpa [t, Nat.mul_comm] using hdm
      rw [Nat.add_mul, one_mul]; omega
    have h2 : librandiRev x < (rb + 1) * 10 ^ (D - L) := by
      have hdm := Nat.div_add_mod (librandiRev x) (10 ^ (D - L))
      have hml := Nat.mod_lt (librandiRev x) hpos
      have : rb * 10 ^ (D - L) + librandiRev x % 10 ^ (D - L) = librandiRev x := by
        simpa [rb, hrev_div, Nat.mul_comm] using hdm
      rw [Nat.add_mul, one_mul]; omega
    simp only [y, s]
    have : (t + rb + 2) * 10 ^ (D - L) = (t + 1) * 10 ^ (D - L) + (rb + 1) * 10 ^ (D - L) := by ring
    omega
  have hy_div_bounds : y / 10 ^ (D - L) = s ∨ y / 10 ^ (D - L) = s + 1 := by
    have hpos : 0 < 10 ^ (D - L) := by positivity
    have hge : s ≤ y / 10 ^ (D - L) := (Nat.le_div_iff_mul_le hpos).mpr hy_lo
    have hlt : y / 10 ^ (D - L) < s + 2 := (Nat.div_lt_iff_lt_mul hpos).mpr hy_hi
    omega
  have hpal_top : ∀ Dy, L ≤ Dy → 10 ^ (Dy - 1) ≤ y → y < 10 ^ Dy → y / 10 ^ (Dy - L) = rbot := by
    intro Dy hLDy hylo hyhi
    set dsy := Nat.digits 10 y
    have hdsy_lt : ∀ d ∈ dsy, d < 10 := fun d hd => Nat.digits_lt_base (by decide) hd
    have hdsy_len : dsy.length = Dy := digits_len_of_bounds y Dy (by omega) hylo hyhi
    have hy_eq : Nat.ofDigits 10 dsy = y := Nat.ofDigits_digits 10 y
    have hbot_eq : bot = Nat.ofDigits 10 (dsy.take L) := by
      rw [← hy_mod, ← hy_eq]; exact ofDigits_take_10 dsy hdsy_lt L (by omega)
    have hrbot_eq : rbot = Nat.ofDigits 10 (dsy.take L).reverse := by
      simp only [rbot]
      rw [hbot_eq, revAux_eq_ofDigits_reverse L 0 (dsy.take L)
        (fun d hd => hdsy_lt d (List.mem_of_mem_take hd)) (List.length_take_of_le (by omega))]
      simp
    have hpal' : dsy.reverse = dsy := hpal
    rw [← hy_eq, ofDigits_drop_10 dsy hdsy_lt (Dy - L) (by omega), hrbot_eq]
    congr 1
    calc dsy.drop (Dy - L)
        = dsy.reverse.drop (dsy.length - L) := by rw [hpal', hdsy_len]
      _ = (dsy.take L).reverse := reverse_drop_eq_take_reverse dsy L (by omega)
  have hpow : 10 ^ D = 10 ^ L * 10 ^ (D - L) := by rw [← pow_add, Nat.add_sub_of_le hLD]
  by_cases hyD : y < 10 ^ D
  · have htop : y / 10 ^ (D - L) = rbot := hpal_top D hLD (by omega) hyD
    have hs_lt : s < 10 ^ L := by
      rw [hpow] at hyD
      have : s * 10 ^ (D - L) < 10 ^ L * 10 ^ (D - L) := lt_of_le_of_lt hy_lo hyD
      exact Nat.lt_of_mul_lt_mul_right this
    have hble : Nat.ble (10 ^ L) s = false := by
      cases h : Nat.ble (10 ^ L) s
      · rfl
      · have := ble_true_le h; omega
    dsimp only [checkWith] at hchk
    change (match (match Nat.ble (10 ^ L) s with | true => false | false => match Nat.beq rbot s with | true => true | false => Nat.beq rbot (s + 1)) with | true => false | false => match (match Nat.ble (10 ^ L) (s + 1) with | false => false | true => match Nat.beq rbot (s / 10) with | true => true | false => Nat.beq rbot ((s + 1) / 10)) with | true => false | false => true) = true at hchk
    rw [hble] at hchk
    rcases hy_div_bounds with h1 | h2
    · have heq : Nat.beq rbot s = true := Nat.beq_eq.mpr (htop.symm.trans h1)
      rw [heq] at hchk; simp at hchk
    · have heq : Nat.beq rbot (s + 1) = true := Nat.beq_eq.mpr (htop.symm.trans h2)
      cases h0 : Nat.beq rbot s <;> rw [h0] at hchk <;> simp [heq] at hchk
  · push Not at hyD
    have hyD1 : y < 10 ^ (D + 1) := by rw [pow_succ]; omega
    have htop : y / 10 ^ (D + 1 - L) = rbot := hpal_top (D + 1) (by omega) (by simpa using hyD) hyD1
    have hdiv10 : y / 10 ^ (D + 1 - L) = (y / 10 ^ (D - L)) / 10 := by
      have hsub : D + 1 - L = (D - L) + 1 := by omega
      rw [hsub, pow_succ, Nat.div_div_eq_div_mul]
    have hs_ge : 10 ^ L ≤ s + 1 := by
      rw [hpow] at hyD
      have : 10 ^ L * 10 ^ (D - L) < (s + 2) * 10 ^ (D - L) := lt_of_le_of_lt hyD hy_hi
      have := Nat.lt_of_mul_lt_mul_right this
      omega
    have hble : Nat.ble (10 ^ L) (s + 1) = true := Nat.ble_eq.mpr hs_ge
    dsimp only [checkWith] at hchk
    change (match (match Nat.ble (10 ^ L) s with | true => false | false => match Nat.beq rbot s with | true => true | false => Nat.beq rbot (s + 1)) with | true => false | false => match (match Nat.ble (10 ^ L) (s + 1) with | false => false | true => match Nat.beq rbot (s / 10) with | true => true | false => Nat.beq rbot ((s + 1) / 10)) with | true => false | false => true) = true at hchk
    rw [hble] at hchk
    rcases hy_div_bounds with h1 | h2
    · have heq : Nat.beq rbot (s / 10) = true := Nat.beq_eq.mpr (by rw [← htop, hdiv10, h1])
      cases hA : (match Nat.ble (10 ^ L) s with | true => false | false => match Nat.beq rbot s with | true => true | false => Nat.beq rbot (s + 1)) <;>
        rw [hA] at hchk <;> simp [heq] at hchk
    · have heq : Nat.beq rbot ((s + 1) / 10) = true := Nat.beq_eq.mpr (by rw [← htop, hdiv10, h2])
      cases hA : (match Nat.ble (10 ^ L) s with | true => false | false => match Nat.beq rbot s with | true => true | false => Nat.beq rbot (s + 1)) <;>
        rw [hA] at hchk <;> simp at hchk
      cases h0 : Nat.beq rbot (s / 10) <;> rw [h0] at hchk <;> simp [heq] at hchk

def FibInv (k : ℕ) (st : FibState) : Prop :=
  st.amod = Nat.fib k % mod26 ∧
  st.bmod = Nat.fib (k + 1) % mod26 ∧
  st.alo * 10 ^ st.e ≤ Nat.fib k ∧ Nat.fib k ≤ st.ahi * 10 ^ st.e ∧
  st.blo * 10 ^ st.e ≤ Nat.fib (k + 1) ∧ Nat.fib (k + 1) ≤ st.bhi * 10 ^ st.e

lemma initState_inv : FibInv 0 initState := by
  simp [FibInv, initState, Nat.fib_zero, Nat.fib_one, mod26]

lemma stepState_inv {k : ℕ} {st : FibState} (h : FibInv k st) :
    FibInv (k + 1) (stepState st) := by
  rcases h with ⟨ha_mod, hb_mod, ha_lo, ha_hi, hb_lo, hb_hi⟩
  have hfib : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hcmod : (st.amod + st.bmod) % mod26 = Nat.fib (k + 2) % mod26 := by
    rw [hfib, ha_mod, hb_mod, ← Nat.add_mod]
  have hclo : (st.alo + st.blo) * 10 ^ st.e ≤ Nat.fib (k + 2) := by
    rw [hfib, Nat.add_mul]; omega
  have hchi : Nat.fib (k + 2) ≤ (st.ahi + st.bhi) * 10 ^ st.e := by
    rw [hfib, Nat.add_mul]; omega
  unfold stepState
  dsimp only
  cases hle : Nat.ble prec35 (st.alo + st.blo)
  · exact ⟨hb_mod, hcmod, hb_lo, hb_hi, hclo, hchi⟩
  · refine ⟨hb_mod, hcmod, ?_, ?_, ?_, ?_⟩
    · calc (st.blo / 10) * 10 ^ (st.e + 1)
          = (st.blo / 10 * 10) * 10 ^ st.e := by rw [pow_succ']; ring
        _ ≤ st.blo * 10 ^ st.e := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ Nat.fib (k + 1) := hb_lo
    · calc Nat.fib (k + 1)
          ≤ st.bhi * 10 ^ st.e := hb_hi
        _ ≤ ((st.bhi + 9) / 10 * 10) * 10 ^ st.e := Nat.mul_le_mul_right _ (by omega)
        _ = ((st.bhi + 9) / 10) * 10 ^ (st.e + 1) := by rw [pow_succ']; ring
    · calc ((st.alo + st.blo) / 10) * 10 ^ (st.e + 1)
          = ((st.alo + st.blo) / 10 * 10) * 10 ^ st.e := by rw [pow_succ']; ring
        _ ≤ (st.alo + st.blo) * 10 ^ st.e := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ Nat.fib (k + 2) := hclo
    · calc Nat.fib (k + 2)
          ≤ (st.ahi + st.bhi) * 10 ^ st.e := hchi
        _ ≤ (((st.ahi + st.bhi) + 9) / 10 * 10) * 10 ^ st.e := Nat.mul_le_mul_right _ (by omega)
        _ = (((st.ahi + st.bhi) + 9) / 10) * 10 ^ (st.e + 1) := by rw [pow_succ']; ring

lemma iterStep_inv (n : ℕ) : ∀ (k : ℕ) (st : FibState), FibInv k st → FibInv (k + n) (iterStep n st) := by
  induction n with
  | zero => intro k st h; simpa [iterStep] using h
  | succ n ih =>
    intro k st h
    simpa [iterStep, Nat.add_assoc, Nat.add_comm 1 n] using ih (k + 1) (stepState st) (stepState_inv h)

lemma checkState_sound {k : ℕ} {st : FibState} (hinv : FibInv k st) (hchk : checkState st = true) :
    ¬ librandiTest (Nat.fib (k + 1)) := by
  set x := Nat.fib (k + 1)
  rcases hinv with ⟨_, hb_mod, _, _, hb_lo, hb_hi⟩
  unfold checkState at hchk
  cases h1 : Nat.ble prec34 st.blo <;> rw [h1] at hchk
  · cases hchk
  cases h2 : Nat.ble st.blo st.bhi <;> rw [h2] at hchk
  · cases hchk
  cases h3 : Nat.ble prec35 st.bhi <;> rw [h3] at hchk
  · have hblo : prec34 ≤ st.blo := ble_true_le h1
    have hle : st.blo ≤ st.bhi := ble_true_le h2
    have hbhi : st.bhi < prec35 := ble_false_lt h3
    set D := 35 + st.e
    have hprec34 : prec34 = 10 ^ 34 := by decide
    have hprec35 : prec35 = 10 ^ 35 := by decide
    have hshift9 : shift9 = 10 ^ 9 := by decide
    have hshift31 : shift31 = 10 ^ 31 := by decide
    have hmod4 : mod4 = 10 ^ 4 := by decide
    have hmod26 : mod26 = 10 ^ 26 := by decide
    have hx_lo : 10 ^ (D - 1) ≤ x := by
      have hD : D - 1 = 34 + st.e := by omega
      rw [hD, pow_add, ← hprec34]
      exact le_trans (Nat.mul_le_mul_right _ hblo) hb_lo
    have hx_hi : x < 10 ^ D := by
      have hD : D = 35 + st.e := rfl
      rw [hD, pow_add, ← hprec35]
      exact lt_of_le_of_lt hb_hi (Nat.mul_lt_mul_of_pos_right hbhi (by positivity))
    have hx_div_hi : x / 10 ^ st.e ≤ st.bhi := by
      by_contra hlt
      push Not at hlt
      have h1' : (st.bhi + 1) * 10 ^ st.e ≤ x := (Nat.le_div_iff_mul_le (by positivity)).mp hlt
      have h2' : 0 < 10 ^ st.e := by positivity
      have h3' : (st.bhi + 1) * 10 ^ st.e = st.bhi * 10 ^ st.e + 10 ^ st.e := by ring
      omega
    cases h4 : checkFast4 st <;> rw [h4] at hchk
    · unfold checkFull26 at hchk
      dsimp only at hchk
      have hdiv_lo : st.blo / shift9 ≤ x / 10 ^ (D - 26) := by
        have hsub : D - 26 = 9 + st.e := by omega
        rw [hsub, pow_add, ← hshift9, mul_comm, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).mpr hb_lo)
      have hdiv_hi : x / 10 ^ (D - 26) ≤ st.bhi / shift9 := by
        have hsub : D - 26 = 9 + st.e := by omega
        rw [hsub, pow_add, ← hshift9, mul_comm, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hx_div_hi
      cases heq : Nat.beq (st.blo / shift9) (st.bhi / shift9) <;> rw [heq] at hchk
      · cases heq1 : Nat.beq (st.blo / shift9 + 1) (st.bhi / shift9) <;> rw [heq1] at hchk
        · cases hchk
        · have h1eq := beq_true_eq heq1
          cases hc1 : checkWith 26 mod26 st.bmod (st.blo / shift9) <;> rw [hc1] at hchk
          · cases hchk
          · have hcases : x / 10 ^ (D - 26) = st.blo / shift9 ∨ x / 10 ^ (D - 26) = st.bhi / shift9 := by omega
            rcases hcases with ht | ht
            · rw [← ht, hb_mod, hmod26] at hc1
              exact checkWith_sound 26 D x (by decide) (by omega) hx_lo hx_hi hc1
            · rw [← ht, hb_mod, hmod26] at hchk
              exact checkWith_sound 26 D x (by decide) (by omega) hx_lo hx_hi hchk
      · have h0eq := beq_true_eq heq
        have ht : x / 10 ^ (D - 26) = st.blo / shift9 := by omega
        rw [← ht, hb_mod, hmod26] at hchk
        exact checkWith_sound 26 D x (by decide) (by omega) hx_lo hx_hi hchk
    · unfold checkFast4 at h4
      dsimp only at h4
      cases heq : Nat.beq (st.blo / shift31) (st.bhi / shift31) <;> rw [heq] at h4
      · cases h4
      · have h0eq := beq_true_eq heq
        have hdiv_lo : st.blo / shift31 ≤ x / 10 ^ (D - 4) := by
          have hsub : D - 4 = 31 + st.e := by omega
          rw [hsub, pow_add, ← hshift31, mul_comm, ← Nat.div_div_eq_div_mul]
          exact Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).mpr hb_lo)
        have hdiv_hi : x / 10 ^ (D - 4) ≤ st.bhi / shift31 := by
          have hsub : D - 4 = 31 + st.e := by omega
          rw [hsub, pow_add, ← hshift31, mul_comm, ← Nat.div_div_eq_div_mul]
          exact Nat.div_le_div_right hx_div_hi
        have ht : x / 10 ^ (D - 4) = st.blo / shift31 := by omega
        have hmod : st.bmod % mod4 = x % 10 ^ 4 := by
          rw [hb_mod, hmod26, hmod4, Nat.mod_mod_of_dvd]
          exact Nat.pow_dvd_pow 10 (by decide)
        rw [hmod, ← ht, hmod4] at h4
        exact checkWith_sound 4 D x (by decide) (by omega) hx_lo hx_hi h4
  · cases hchk

lemma runCheck_sound (n : ℕ) :
    ∀ (k : ℕ) (st st' : FibState), FibInv k st → runCheck n st = some st' →
      ∀ j, j < n → ¬ librandiTest (Nat.fib (k + j + 1)) := by
  induction n with
  | zero => intro _ _ _ _ _ j hj; omega
  | succ n ih =>
    intro k st st' hinv hrun j hj
    simp only [runCheck] at hrun
    cases hc : checkState st <;> rw [hc] at hrun
    · cases hrun
    · cases j with
      | zero => exact checkState_sound hinv hc
      | succ j' =>
        have := ih (k + 1) (stepState st) st' (stepState_inv hinv) hrun j' (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this

private def checkSmallRange : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, a, b =>
    let y := b + librandiRev b
    if (Nat.digits 10 y).reverse == Nat.digits 10 y then false
    else checkSmallRange n b (a + b)

private lemma checkSmallRange_sound (n : ℕ) :
    ∀ (k : ℕ), checkSmallRange n (Nat.fib k) (Nat.fib (k + 1)) = true →
      ∀ j, j < n → ¬ librandiTest (Nat.fib (k + j + 1)) := by
  induction n with
  | zero => intro _ _ j hj; omega
  | succ n ih =>
    intro k h j hj
    unfold checkSmallRange at h
    dsimp only at h
    cases hbeq : ((Nat.digits 10 (Nat.fib (k + 1) + librandiRev (Nat.fib (k + 1)))).reverse ==
        Nat.digits 10 (Nat.fib (k + 1) + librandiRev (Nat.fib (k + 1))))
    · rw [hbeq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases j with
      | zero =>
        intro hpal
        have : ((Nat.digits 10 (Nat.fib (k + 1) + librandiRev (Nat.fib (k + 1)))).reverse ==
            Nat.digits 10 (Nat.fib (k + 1) + librandiRev (Nat.fib (k + 1)))) = true :=
          beq_iff_eq.mpr hpal
        rw [this] at hbeq
        cases hbeq
      | succ j' =>
        have hfib2 : Nat.fib k + Nat.fib (k + 1) = Nat.fib (k + 2) := Nat.fib_add_two.symm
        rw [hfib2] at h
        have := ih (k + 1) h j' (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
    · rw [hbeq] at h
      simp only [↓reduceIte] at h
      cases h

private def fibPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := fibPair n
    (p.2, p.1 + p.2)

private lemma fibPair_eq (n : ℕ) : fibPair n = (Nat.fib n, Nat.fib (n + 1)) := by
  induction n with
  | zero => simp [fibPair, Nat.fib_zero, Nat.fib_one]
  | succ n ih =>
    simp only [fibPair, ih, Prod.mk.injEq, true_and]
    exact Nat.fib_add_two.symm

private theorem fib_93_val : Nat.fib 93 = 12200160415121876738 := by
  have h : (fibPair 93).1 = Nat.fib 93 := congr_arg Prod.fst (fibPair_eq 93)
  rw [← h]
  decide +kernel

private theorem fib_94_val : Nat.fib 94 = 19740274219868223167 := by
  have h : (fibPair 93).2 = Nat.fib 94 := congr_arg Prod.snd (fibPair_eq 93)
  rw [← h]
  decide +kernel

private theorem small_94_169 : checkSmallRange 76 12200160415121876738 19740274219868223167 = true := by
  decide +kernel

private theorem run_169_300000 : runCheck 299831 st_169 = some st_300000 := by
  have h1 : runCheck 29831 st_169 = some st_30000 := slice_S01
  have h2 := runCheck_add 29831 30000 st_169 st_30000 st_60000 h1 slice_S02
  have h3 := runCheck_add 59831 30000 st_169 st_60000 st_90000 h2 slice_S03
  have h4 := runCheck_add 89831 30000 st_169 st_90000 st_120000 h3 slice_S04
  have h5 := runCheck_add 119831 30000 st_169 st_120000 st_150000 h4 slice_S05
  have h6 := runCheck_add 149831 30000 st_169 st_150000 st_180000 h5 slice_S06
  have h7 := runCheck_add 179831 30000 st_169 st_180000 st_210000 h6 slice_S07
  have h8 := runCheck_add 209831 30000 st_169 st_210000 st_240000 h7 slice_S08
  have h9 := runCheck_add 239831 30000 st_169 st_240000 st_270000 h8 slice_S09
  exact runCheck_add 269831 30000 st_169 st_270000 st_300000 h9 slice_S10

theorem wishpool_solution : wishpool_target_prop := by
  intro k hgt htest
  by_contra hle
  push Not at hle
  have hk94 : 94 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hmono : Nat.fib k ≤ Nat.fib 93 := Nat.fib_mono (by omega)
    rw [fib_93_val] at hmono
    omega
  by_cases hk170 : k < 170
  · have hsm : checkSmallRange 76 (Nat.fib 93) (Nat.fib 94) = true := by
      rw [fib_93_val, fib_94_val]
      exact small_94_169
    have hno := checkSmallRange_sound 76 93 hsm (k - 94) (by omega)
    have heq : 93 + (k - 94) + 1 = k := by omega
    rw [heq] at hno
    exact hno htest
  · push Not at hk170
    have hinv169 : FibInv 169 st_169 := by
      rw [← init_to_169]
      simpa using iterStep_inv 169 0 initState initState_inv
    have hno := runCheck_sound 299831 169 st_169 st_300000 hinv169 run_169_300000 (k - 170) (by omega)
    have heq : 169 + (k - 170) + 1 = k := by omega
    rw [heq] at hno
    exact hno htest
