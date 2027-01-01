/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GroupTheory.FreeGroup.NielsenGeneration

/-!
# Kernel arithmetic with words in a free group

Words in the first six free generators of `FreeGroup (Fin n)` and their inverses are stored as
natural numbers in base `16`: the digit `2 * i + 2` is the generator `i`, the digit `2 * i + 3` its
inverse, and `0` marks the end. An automorphism that fixes the generators from the seventh on is
stored as the function sending a digit to the word of its image. The file proves that the
operations used in the kernel computations compute products and images in the free group.

## Main results

* `chain_mem`: a computation that ends in single letters shows that a product of automorphisms
  permutes the free generators up to inversion.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutFreeGroupPropertyT

open NielsenGeneration

/-- The generator `i` of the free group of rank `n`, and `1` when `i` is out of range. -/
def gen (n i : ℕ) : FreeGroup (Fin n) := if h : i < n then .of ⟨i, h⟩ else 1

/-- The element of the free group of rank `n` that the digit `d` stands for: the generator `i` for
`d = 2 * i + 2`, its inverse for `d = 2 * i + 3`, and `1` for `d < 2`. -/
def lv (n d : ℕ) : FreeGroup (Fin n) :=
  if d < 2 then 1 else if d % 2 = 0 then gen n (d / 2 - 1) else (gen n (d / 2 - 1))⁻¹

/-- The digit of the inverse letter: `d` with its last bit flipped. -/
def flip1 (d : ℕ) : ℕ := Nat.xor d 1

/-- The digit `flip1 d` is `d + 1` for even `d` and `d - 1` for odd `d`. -/
theorem flip1_eq (d : ℕ) : flip1 d = if d % 2 = 0 then d + 1 else d - 1 := by
  unfold flip1
  change d ^^^ 1 = _
  split_ifs with h
  · exact Nat.xor_one_of_even (Nat.even_iff.mpr h)
  · exact Nat.xor_one_of_odd (Nat.odd_iff.mpr (by omega))

private theorem flip1_lt {d : ℕ} (h : d < 16) : flip1 d < 16 := by
  rw [flip1_eq]; split_ifs <;> omega

/-- The digit `flip1 d` stands for the inverse of the element that `d` stands for. -/
theorem lv_flip1 (n d : ℕ) : lv n (flip1 d) = (lv n d)⁻¹ := by
  rw [flip1_eq]
  rcases Nat.lt_or_ge d 2 with h | h
  · interval_cases d <;> simp [lv]
  rcases Nat.mod_two_eq_zero_or_one d with h' | h'
  · rw [ite_eq_left h', lv, lv, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left h', show (d + 1) / 2 = d / 2 by omega]
  · rw [ite_eq_right (by omega), lv, lv, ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), show (d - 1) / 2 = d / 2 by omega, inv_inv]

section Prod

variable {G : Type*} [Group G]

/-- The product of `g d` over the digits `d` of `w` in base `16`, lowest digit first. -/
def prodL (g : ℕ → G) (w : ℕ) : G :=
  if _h : w = 0 then 1 else g (w % 16) * prodL g (w / 16)
termination_by w
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by norm_num)

private theorem prodL_zero (g : ℕ → G) : prodL g 0 = 1 := by rw [prodL]; simp

private theorem prodL_step {g : ℕ → G} (hg : g 0 = 1) (w : ℕ) :
    prodL g w = g (w % 16) * prodL g (w / 16) := by
  by_cases h : w = 0
  · subst h; simp [prodL_zero, hg]
  · rw [prodL, dite_eq_right h]

private theorem map_prodL {G' : Type*} [Group G'] (φ : G →* G') {g : ℕ → G} {g' : ℕ → G'}
    (h : ∀ d < 16, g' d = φ (g d)) (w : ℕ) : prodL g' w = φ (prodL g w) := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hw : w = 0
    · subst hw; simp [prodL_zero]
    · rw [prodL.eq_1 g' w, dite_eq_right hw, prodL.eq_1 g w, dite_eq_right hw, map_mul,
        h _ (Nat.mod_lt _ (by norm_num)),
        ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hw) (by norm_num))]

end Prod

/-- The element of the free group of rank `n` that the word `w` stands for, read from its lowest
digit. -/
def evL (n w : ℕ) : FreeGroup (Fin n) := prodL (lv n) w

/- The word `w` read from its highest digit. -/
private def evR (n w : ℕ) : FreeGroup (Fin n) := (prodL (fun d => lv n (flip1 d)) w)⁻¹

private theorem lv_zero (n : ℕ) : lv n 0 = 1 := by simp [lv]

/-- The element of a word, read from its lowest digit, is the element of this digit times the
element of the word without it. -/
theorem evL_step (n w : ℕ) : evL n w = lv n (w % 16) * evL n (w / 16) := prodL_step (lv_zero n) w

private theorem evR_step (n w : ℕ) : evR n w = evR n (w / 16) * lv n (w % 16) := by
  unfold evR
  rw [prodL_step (by simp [lv_flip1, lv_zero]) w, mul_inv_rev, lv_flip1, inv_inv]

private theorem evR_zero (n : ℕ) : evR n 0 = 1 := by simp [evR, prodL_zero]

/-- The word `0` is empty: it stands for `1`. -/
theorem evL_zero (n : ℕ) : evL n 0 = 1 := prodL_zero _

private theorem evR_append (n a : ℕ) {d : ℕ} (hd : d < 16) :
    evR n (16 * a + d) = evR n a * lv n d := by
  rw [evR_step, show (16 * a + d) / 16 = a by omega, show (16 * a + d) % 16 = d by omega]

private theorem evR_digit (n : ℕ) {d : ℕ} (hd : d < 16) : evR n d = lv n d := by
  simpa [evR_zero] using evR_append n 0 hd

/-- A word with the single digit `d < 16` stands for the element of `d`. -/
theorem evL_digit (n : ℕ) {d : ℕ} (hd : d < 16) : evL n d = lv n d := by
  rw [evL_step, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd, evL_zero, mul_one]

/-- Append the letter `d` to the reversed word `a`, whose last letter is its lowest digit, with free
cancellation: `a / 16` if this digit is the inverse of `d`, and `16 * a + d` otherwise. -/
def push (a d : ℕ) : ℕ :=
  Bool.rec (Nat.add (Nat.mul 16 a) d) (Nat.div a 16) (Nat.beq (Nat.mod a 16) (Nat.xor d 1))

/-- Append the word `w` to the reversed word `a` with free cancellation, where `pushW k a w` reads
at most `k` letters of `w`. -/
def pushW (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun a _ => a) (fun _ ih a w =>
    Bool.rec (ih (push a (Nat.mod w 16)) (Nat.div w 16)) a (Nat.beq w 0)) k

/-- Append the image of the word `w` under the substitution `f` to the reversed word `a` with free
cancellation, where `subR f k a w` reads at most `k` letters of `w`. -/
def subR (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun a _ => a) (fun _ ih a w =>
    Bool.rec (ih (pushW (f (Nat.mod w 16)) a (f (Nat.mod w 16))) (Nat.div w 16)) a (Nat.beq w 0)) k

private theorem evR_push (n a : ℕ) {d : ℕ} (hd : d < 16) : evR n (push a d) = evR n a * lv n d := by
  unfold push
  cases h : Nat.beq (Nat.mod a 16) (Nat.xor d 1) with
  | false => exact evR_append n a hd
  | true =>
    have h' : a % 16 = flip1 d := Nat.eq_of_beq_eq_true h
    change evR n (a / 16) = _
    rw [evR_step n a, h', lv_flip1, inv_mul_cancel_right]

private theorem evR_pushW (n : ℕ) (k a w : ℕ) (hw : w ≤ k) :
    evR n (pushW k a w) = evR n a * evL n w := by
  induction k generalizing a w with
  | zero =>
    obtain rfl : w = 0 := by omega
    simp [pushW, evL_zero]
  | succ k ih =>
    change evR n (Bool.rec (pushW k (push a (w % 16)) (w / 16)) a (Nat.beq w 0)) = _
    cases h : Nat.beq w 0 with
    | true =>
      obtain rfl : w = 0 := Nat.eq_of_beq_eq_true h
      simp [evL_zero]
    | false =>
      have h0 : w ≠ 0 := fun h' => by simp [h'] at h
      have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (show 1 < 16 by norm_num)
      change evR n (pushW k (push a (w % 16)) (w / 16)) = _
      rw [ih _ _ (by omega), evR_push _ _ (Nat.mod_lt _ (by norm_num)), evL_step n w, mul_assoc]

private theorem evR_subR (n : ℕ) (f : ℕ → ℕ) (k a w : ℕ) (hw : w ≤ k) :
    evR n (subR f k a w) = evR n a * prodL (fun d => evL n (f d)) w := by
  induction k generalizing a w with
  | zero =>
    obtain rfl : w = 0 := by omega
    simp [subR, prodL_zero]
  | succ k ih =>
    change evR n (Bool.rec (subR f k (pushW (f (w % 16)) a (f (w % 16))) (w / 16)) a
      (Nat.beq w 0)) = _
    cases h : Nat.beq w 0 with
    | true =>
      obtain rfl : w = 0 := Nat.eq_of_beq_eq_true h
      simp [prodL_zero]
    | false =>
      have h0 : w ≠ 0 := fun h' => by simp [h'] at h
      have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (show 1 < 16 by norm_num)
      change evR n (subR f k (pushW (f (w % 16)) a (f (w % 16))) (w / 16)) = _
      rw [ih _ _ (by omega), evR_pushW _ _ _ _ le_rfl, prodL.eq_1 _ w, dite_eq_right h0, mul_assoc]

/-! ### Automorphisms as substitutions -/

/-- The substitution `f` on digits describes the automorphism `α` of the free group of rank `n`: for
every digit `d < 16`, the word `f d` stands for the image under `α` of the element of `d`, and `α`
fixes the generators from the seventh on. -/
def Rep {n : ℕ} (f : ℕ → ℕ) (α : MulAut (FreeGroup (Fin n))) : Prop :=
  (∀ d < 16, α (lv n d) = evL n (f d)) ∧ ∀ i, 6 ≤ i → α (gen n i) = gen n i

/-- The image of the inverse of the reversed word `w` under the substitution `f`, as a reversed
word. -/
def stepS (f : ℕ → ℕ) (w : ℕ) : ℕ := subR (fun d => f (flip1 d)) w 0 w

private theorem evR_stepS {n : ℕ} {f : ℕ → ℕ} {α : MulAut (FreeGroup (Fin n))} (h : Rep f α)
    (w : ℕ) : evR n (stepS f w) = (α (evR n w))⁻¹ := by
  rw [stepS, evR_subR _ _ _ _ _ le_rfl, evR_zero, one_mul,
    map_prodL α.toMonoidHom (g := fun d => lv n (flip1 d))
      (fun d hd => (h.1 _ (flip1_lt hd)).symm)]
  change α _ = _
  rw [← map_inv]
  simp [evR]

/-- Apply a list of substitutions to a reversed word with `stepS`, first to last. -/
def runS (fs : List (ℕ → ℕ)) : ℕ → ℕ := List.rec (fun w => w) (fun f _ ih w => ih (stepS f w)) fs

/-- The product of a list of group elements, with the first element on the right: for automorphisms,
the first one is applied first. -/
def compL {G : Type*} [Group G] : List G → G
  | [] => 1
  | a :: l => compL l * a

private theorem evR_runS {n : ℕ} {fs : List (ℕ → ℕ)} {as : List (MulAut (FreeGroup (Fin n)))}
    (h : List.Forall₂ Rep fs as) (w : ℕ) :
    evR n (runS fs w) = compL as (evR n w) ∨ evR n (runS fs w) = (compL as (evR n w))⁻¹ := by
  induction h generalizing w with
  | nil => exact Or.inl rfl
  | @cons f a fs as hf _ ih =>
    change evR n (runS fs (stepS f w)) = _ ∨ evR n (runS fs (stepS f w)) = _
    rcases ih (stepS f w) with h | h
    · right; rw [h, evR_stepS hf, map_inv]; rfl
    · left; rw [h, evR_stepS hf, map_inv, inv_inv]; rfl

/-- The test whether the word `w` is a single letter among the first six generators and their
inverses, that is, `2 ≤ w ≤ 13`. -/
def isL (w : ℕ) : Bool := Bool.rec false (Nat.ble w 13) (Nat.ble 2 w)

/-- The test whether the substitutions `fs`, applied first to last, send each of the first six
generators to a single letter. -/
def chkL (fs : List (ℕ → ℕ)) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
    (isL (runS fs 12)) (isL (runS fs 10))) (isL (runS fs 8))) (isL (runS fs 6)))
    (isL (runS fs 4))) (isL (runS fs 2))

/-- If the conjunction `Bool.rec false b a` of two Booleans is true, then `a` and `b` are true. -/
theorem of_boolRec {a b : Bool} (h : (Bool.rec false b a : Bool) = true) : a = true ∧ b = true := by
  cases a <;> simp_all

private theorem isL_ev {n w : ℕ} (hn : 6 ≤ n) (h : isL w = true) :
    ∃ j : Fin n, evR n w = .of j ∨ evR n w = (.of j)⁻¹ := by
  obtain ⟨h1, h2⟩ := of_boolRec h
  have h1 : 2 ≤ w := Nat.le_of_ble_eq_true h1
  have h2 : w ≤ 13 := Nat.le_of_ble_eq_true h2
  refine ⟨⟨w / 2 - 1, by omega⟩, ?_⟩
  rw [evR_digit n (by omega), lv, ite_eq_right (by omega), gen, dite_eq_left (by omega)]
  split_ifs <;> simp

private theorem compL_gen {n : ℕ} {fs : List (ℕ → ℕ)} {as : List (MulAut (FreeGroup (Fin n)))}
    (h : List.Forall₂ Rep fs as) {i : ℕ} (hi : 6 ≤ i) : compL as (gen n i) = gen n i := by
  induction h with
  | nil => rfl
  | @cons f a fs as hf _ ih =>
    change compL as (a (gen n i)) = _
    rw [hf.2 _ hi, ih]

/-- **Soundness of the letter check.** Let `n ≥ 6`, and let the substitutions `fs` describe the
automorphisms `as` of the free group of rank `n`, one by one. If the check `chkL fs` succeeds, that
is, if the substitutions send each of the first six generators to a single letter, the product
`compL as` is a signed permutation. -/
theorem chain_mem {n : ℕ} (hn : 6 ≤ n) {fs : List (ℕ → ℕ)}
    {as : List (MulAut (FreeGroup (Fin n)))} (h : List.Forall₂ Rep fs as)
    (hc : chkL fs = true) : compL as ∈ signedPerm (Fin n) := by
  intro i
  have key : ∀ d < 16, isL (runS fs d) = true →
      ∃ j : Fin n, compL as (lv n d) = .of j ∨ compL as (lv n d) = (.of j)⁻¹ := by
    intro d hd hl
    obtain ⟨j, hj⟩ := isL_ev hn hl
    rw [← evR_digit n hd]
    refine ⟨j, ?_⟩
    rcases evR_runS h d with h' | h' <;> rw [h'] at hj
    · exact hj
    · rcases hj with hj | hj
      · right; rw [← hj, inv_inv]
      · left; exact inv_injective hj
  obtain ⟨h2, h4⟩ := of_boolRec hc
  obtain ⟨h4, h6⟩ := of_boolRec h4
  obtain ⟨h6, h8⟩ := of_boolRec h6
  obtain ⟨h8, h10⟩ := of_boolRec h8
  obtain ⟨h10, h12⟩ := of_boolRec h10
  have hlv : ∀ k : ℕ, k < 6 → ∀ hk : k < n, lv n (2 * k + 2) = .of (⟨k, hk⟩ : Fin n) := by
    intro k hk hk'
    rw [lv, ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * k + 2) / 2 - 1 = k by omega, gen, dite_eq_left hk']
  rcases Nat.lt_or_ge i 6 with hi | hi
  · have := hlv i hi i.2
    rw [show (⟨(i : ℕ), i.2⟩ : Fin n) = i from rfl] at this
    rw [← this]
    apply key _ (by omega)
    obtain ⟨i, hi'⟩ := i
    simp only at hi ⊢
    interval_cases i <;> assumption
  · refine ⟨i, Or.inl ?_⟩
    have hg : gen n i = .of i := by rw [gen, dite_eq_left i.2]
    rw [← hg]
    exact compL_gen h hi

/-- If `f` describes `α`, and `σ` describes `β` and sends every digit to a single digit, then the
composition `f ∘ σ` describes `α * β`. -/
theorem Rep.comp {n : ℕ} {f σ : ℕ → ℕ} {α β : MulAut (FreeGroup (Fin n))} (hf : Rep f α)
    (hσ : Rep σ β) (h : ∀ d < 16, σ d < 16) : Rep (fun d => f (σ d)) (α * β) := by
  refine ⟨fun d hd => ?_, fun i hi => ?_⟩
  · change α (β _) = _
    rw [hσ.1 d hd, evL_digit n (h d hd), hf.1 _ (h d hd)]
  · change α (β _) = _
    rw [hσ.2 i hi, hf.2 i hi]

/- Two automorphisms with the same substitution agree. -/
private theorem Rep.unique {n : ℕ} {f : ℕ → ℕ} {α β : MulAut (FreeGroup (Fin n))} (hα : Rep f α)
    (hβ : Rep f β) : α = β := by
  apply MulEquiv.toMonoidHom_injective
  ext i
  change α (.of i) = β (.of i)
  have hg : gen n i = .of i := by rw [gen, dite_eq_left i.2]
  rw [← hg]
  rcases Nat.lt_or_ge i 6 with hi | hi
  · have := (hα.1 (2 * i + 2) (by omega)).trans (hβ.1 (2 * i + 2) (by omega)).symm
    rwa [lv, ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * (i : ℕ) + 2) / 2 - 1 = i by omega] at this
  · rw [hα.2 _ hi, hβ.2 _ hi]

/-! ### Building the automorphism of a pair of inverse substitutions -/

/-- The test whether `f` sends the unused digits `0`, `1` to the empty word, fixes the unused digits
`14`, `15`, and sends each of the first six generators and its inverse to words whose product
cancels to the empty word. -/
def okSub (f : ℕ → ℕ) : Bool :=
  [0, 1].all (fun d => Nat.beq (f d) 0) && [14, 15].all (fun d => Nat.beq (f d) d) &&
    [2, 4, 6, 8, 10, 12].all (fun d =>
      Nat.beq (pushW (f (d + 1)) (pushW (f d) 0 (f d)) (f (d + 1))) 0)

/-- The test whether `f` and `g` pass `okSub` and are inverse to each other on the first six
generators. -/
def okPair (f g : ℕ → ℕ) : Bool :=
  okSub f && okSub g && [2, 4, 6, 8, 10, 12].all (fun d =>
    Nat.beq (runS [f, g] d) d && Nat.beq (runS [g, f] d) d)

/- The endomorphism of a substitution. -/
private def endoS (n : ℕ) (f : ℕ → ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i => if (i : ℕ) < 6 then evL n (f (2 * i + 2)) else .of i

private theorem endoS_gen {n : ℕ} (f : ℕ → ℕ) {i : ℕ} (hi : 6 ≤ i) :
    endoS n f (gen n i) = gen n i := by
  rw [gen]
  split_ifs with h
  · simp [endoS, Nat.not_lt.mpr hi]
  · simp

private theorem endoS_lv {n : ℕ} (hn : 6 ≤ n) {f : ℕ → ℕ} (h : okSub f = true) :
    ∀ d < 16, endoS n f (lv n d) = evL n (f d) := by
  simp only [okSub, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h14, h15⟩, h2, h4, h6, h8, h10, h12⟩ := h
  have heven : ∀ k < 6, endoS n f (lv n (2 * k + 2)) = evL n (f (2 * k + 2)) := by
    intro k hk
    rw [lv, ite_eq_right (by omega), ite_eq_left (by omega),
      show (2 * k + 2) / 2 - 1 = k by omega, gen, dite_eq_left (by omega)]
    simp [endoS, hk]
  have hodd : ∀ d, evR n (pushW (f (d + 1)) (pushW (f d) 0 (f d)) (f (d + 1))) = 1 →
      evL n (f (d + 1)) = (evL n (f d))⁻¹ := by
    intro d hd
    rw [evR_pushW _ _ _ _ le_rfl, evR_pushW _ _ _ _ le_rfl, evR_zero, one_mul] at hd
    exact (inv_eq_of_mul_eq_one_right hd).symm
  have hodd' : ∀ k < 6, Nat.beq (pushW (f (2 * k + 2 + 1)) (pushW (f (2 * k + 2)) 0 (f (2 * k + 2)))
      (f (2 * k + 2 + 1))) 0 = true → endoS n f (lv n (2 * k + 3)) = evL n (f (2 * k + 3)) := by
    intro k hk hd
    have := hodd (2 * k + 2) (by rw [Nat.eq_of_beq_eq_true hd, evR_zero])
    rw [show 2 * k + 3 = 2 * k + 2 + 1 from rfl, this, ← heven k hk, ← map_inv, ← lv_flip1,
      flip1_eq, ite_eq_left (by omega)]
  intro d hd
  have e14 : endoS n f (gen n 6) = gen n 6 := endoS_gen f le_rfl
  interval_cases d
  · rw [Nat.eq_of_beq_eq_true h0]; simp [lv, evL_zero]
  · rw [Nat.eq_of_beq_eq_true h1]; simp [lv, evL_zero]
  · exact heven 0 (by norm_num)
  · exact hodd' 0 (by norm_num) h2
  · exact heven 1 (by norm_num)
  · exact hodd' 1 (by norm_num) h4
  · exact heven 2 (by norm_num)
  · exact hodd' 2 (by norm_num) h6
  · exact heven 3 (by norm_num)
  · exact hodd' 3 (by norm_num) h8
  · exact heven 4 (by norm_num)
  · exact hodd' 4 (by norm_num) h10
  · exact heven 5 (by norm_num)
  · exact hodd' 5 (by norm_num) h12
  · rw [Nat.eq_of_beq_eq_true h14, evL_digit n (by norm_num)]; simpa [lv] using e14
  · rw [Nat.eq_of_beq_eq_true h15, evL_digit n (by norm_num)]; simpa [lv] using e14

/-- **Automorphisms from inverse substitutions.** Let `n ≥ 6`. If `f` and `g` pass the check
`okPair`, there is an automorphism of the free group of rank `n` that `f` describes and whose
inverse `g` describes. -/
theorem exists_rep {n : ℕ} (hn : 6 ≤ n) {f g : ℕ → ℕ} (h : okPair f g = true) :
    ∃ α : MulAut (FreeGroup (Fin n)), Rep f α ∧ Rep g α⁻¹ := by
  rw [okPair, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hf, hg⟩, h⟩ := h
  have hF := endoS_lv hn hf
  have hG := endoS_lv hn hg
  have hrun : ∀ {f g : ℕ → ℕ}, (∀ d < 16, endoS n f (lv n d) = evL n (f d)) →
      (∀ d < 16, endoS n g (lv n d) = evL n (g d)) → ∀ d < 16,
      evR n (runS [f, g] d) = endoS n g (endoS n f (lv n d)) := by
    intro f g hF hG d hd
    have step : ∀ {f : ℕ → ℕ}, (∀ d < 16, endoS n f (lv n d) = evL n (f d)) → ∀ w,
        evR n (stepS f w) = (endoS n f (evR n w))⁻¹ := by
      intro f hF w
      rw [stepS, evR_subR _ _ _ _ _ le_rfl, evR_zero, one_mul,
        map_prodL (endoS n f) (g := fun d => lv n (flip1 d))
          (fun d hd => (hF _ (flip1_lt hd)).symm), ← map_inv]
      simp [evR]
    change evR n (stepS g (stepS f d)) = _
    rw [step hG, step hF, map_inv, inv_inv, evR_digit n hd]
  have inv : ∀ {f g : ℕ → ℕ}, (∀ d < 16, endoS n f (lv n d) = evL n (f d)) →
      (∀ d < 16, endoS n g (lv n d) = evL n (g d)) →
      (∀ k < 6, Nat.beq (runS [f, g] (2 * k + 2)) (2 * k + 2) = true) →
      (endoS n g).comp (endoS n f) = MonoidHom.id _ := by
    intro f g hF hG h
    ext i
    have hgi : gen n i = .of i := by rw [gen, dite_eq_left i.2]
    change endoS n g (endoS n f (.of i)) = .of i
    rw [← hgi]
    rcases Nat.lt_or_ge i 6 with hi | hi
    · have hl : lv n (2 * i + 2) = gen n i := by
        rw [lv, ite_eq_right (by omega), ite_eq_left (by omega),
          show (2 * (i : ℕ) + 2) / 2 - 1 = i by omega]
      rw [← hl, ← hrun hF hG _ (by omega), Nat.eq_of_beq_eq_true (h i hi),
        evR_digit n (by omega)]
    · rw [endoS_gen f hi, endoS_gen g hi]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨a2, b2⟩, ⟨a4, b4⟩, ⟨a6, b6⟩, ⟨a8, b8⟩, ⟨a10, b10⟩, a12, b12⟩ := h
  have hgf := inv hF hG (fun k hk => by interval_cases k <;> assumption)
  have hfg := inv hG hF (fun k hk => by interval_cases k <;> assumption)
  let α : MulAut (FreeGroup (Fin n)) :=
    { toFun := endoS n f
      invFun := endoS n g
      left_inv := fun x => DFunLike.congr_fun hgf x
      right_inv := fun x => DFunLike.congr_fun hfg x
      map_mul' := map_mul _ }
  exact ⟨α, ⟨hF, fun i hi => endoS_gen f hi⟩, hG, fun i hi => endoS_gen g hi⟩

end MathlibExt.GroupTheory.AutFreeGroupPropertyT
