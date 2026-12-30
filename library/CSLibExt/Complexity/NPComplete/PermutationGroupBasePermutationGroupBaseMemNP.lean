/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PermutationGroupBaseDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.GroupTheory.OrderOfElement

/-!
# PERMUTATION GROUP BASE belongs to NP

The certificate for `permutationGroupBase_mem_NP` records a proposed base and coset
representatives for its chain of point stabilizers. Factorization traces certify that products
of representatives and all input generators have the prescribed form. The subgroup formed by
these factorizations has trivial pointwise stabilizer on the proposed base.

A nonempty generator list bounds the degree by the input length. For an empty generator list,
the group is trivial and the verifier checks the bound directly.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PermutationGroupBase

-- Algebra of products along a chain of representatives.
private abbrev Perm (n : Nat) := Equiv.Perm (Fin n)
private abbrev Level (n : Nat) := Fin n × List (Perm n)

private def factors {n : Nat} : List (Level n) → Set (Perm n)
  | [] => {1}
  | (_, T) :: L => {g | ∃ t ∈ T, ∃ h ∈ factors L, g = t * h}

private def triangular {n : Nat} : List (Level n) → Prop
  | [] => True
  | (b, T) :: L =>
      1 ∈ T ∧ (∀ t ∈ T, t b = b → t = 1) ∧
        (∀ l ∈ L, ∀ t ∈ l.2, t b = b) ∧ triangular L

private theorem factors_fix {n : Nat} (L : List (Level n)) (b : Fin n)
    (H : ∀ l ∈ L, ∀ t ∈ l.2, t b = b) {g : Perm n} (hg : g ∈ factors L) :
    g b = b := by
  induction L generalizing g with
  | nil =>
    have : g = 1 := hg
    simp [this]
  | cons l L ih =>
    obtain ⟨t, ht, u, hu, rfl⟩ := hg
    change t (u b) = b
    rw [ih (fun l hl => H l (List.mem_cons_of_mem _ hl)) hu]
    exact H l (List.mem_cons_self ..) t ht

private theorem factors_trim {n : Nat} {b : Fin n} {T : List (Perm n)}
    {L : List (Level n)} (H : triangular ((b, T) :: L))
    {g : Perm n} (hg : g ∈ factors ((b, T) :: L)) (hb : g b = b) :
    g ∈ factors L := by
  obtain ⟨t, ht, u, hu, rfl⟩ := hg
  change t (u b) = b at hb
  rw [factors_fix L b H.2.2.1 hu] at hb
  simpa [H.2.1 t ht hb] using hu

private theorem factors_free {n : Nat} {L : List (Level n)} (H : triangular L)
    {g : Perm n} (hg : g ∈ factors L) (hb : ∀ l ∈ L, g l.1 = l.1) : g = 1 := by
  induction L with
  | nil => exact hg
  | cons l L ih =>
    obtain ⟨b, T⟩ := l
    exact ih H.2.2.2 (factors_trim H hg (hb _ (List.mem_cons_self ..)))
      (fun l hl => hb l (List.mem_cons_of_mem _ hl))

private theorem one_factors {n : Nat} {L : List (Level n)} (H : triangular L) :
    1 ∈ factors L := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    obtain ⟨b, T⟩ := l
    exact ⟨1, H.1, 1, ih H.2.2.2, (mul_one _).symm⟩

private def productsFactor {n : Nat} (L : List (Level n)) : Prop :=
  ∀ l ∈ L, ∀ m ∈ L, ∀ s ∈ l.2, ∀ t ∈ m.2, s * t ∈ factors L

private theorem factors_mul {n : Nat} {L : List (Level n)} (H : triangular L)
    (P : productsFactor L) {g h : Perm n} (hg : g ∈ factors L) (hh : h ∈ factors L) :
    g * h ∈ factors L := by
  induction L generalizing g h with
  | nil =>
    have hg' : g = 1 := hg
    simpa [hg'] using hh
  | cons l L ih =>
    obtain ⟨b, T⟩ := l
    have htail : productsFactor L := by
      intro l hl m hm s hs t ht
      refine factors_trim H
        (P l (List.mem_cons_of_mem _ hl) m (List.mem_cons_of_mem _ hm) s hs t ht) ?_
      change s (t b) = b
      rw [H.2.2.1 m hm t ht, H.2.2.1 l hl s hs]
    have hmul := @ih H.2.2.2 htail
    have leftRep : ∀ l ∈ (b, T) :: L, ∀ s ∈ l.2,
        ∀ z ∈ factors ((b, T) :: L), s * z ∈ factors ((b, T) :: L) := by
      intro l hl s hs z hz
      obtain ⟨t, ht, u, hu, rfl⟩ := hz
      obtain ⟨v, hv, w, hw, he⟩ := P l hl (b, T) (List.mem_cons_self ..) s hs t ht
      exact ⟨v, hv, w * u, hmul hw hu, by rw [← mul_assoc, he, mul_assoc]⟩
    have leftFactors : ∀ (M : List (Level n)), M ⊆ (b, T) :: L →
        ∀ a ∈ factors M, ∀ z ∈ factors ((b, T) :: L), a * z ∈ factors ((b, T) :: L) := by
      intro M
      induction M with
      | nil =>
        intro _ a ha z hz
        have ha' : a = 1 := ha
        simpa [ha'] using hz
      | cons m M hm =>
        intro hsub a ha z hz
        obtain ⟨s, hs, u, hu, rfl⟩ := ha
        rw [mul_assoc]
        exact leftRep m (hsub (List.mem_cons_self ..)) s hs _ <|
          hm (fun r hr => hsub (List.mem_cons_of_mem _ hr)) u hu z hz
    exact leftFactors _ (fun _ h => h) g hg h hh

private theorem group_le_factors {i : PermutationGroupBaseInstance} {L : List (Level i.1)}
    (H : triangular L) (P : productsFactor L)
    (G : generators i ⊆ factors L) : (group i : Set (Perm i.1)) ⊆ factors L := by
  let S : Subgroup (Perm i.1) :=
    { carrier := factors L
      one_mem' := one_factors H
      mul_mem' := factors_mul H P
      inv_mem' := by
        intro g hg
        have hp : ∀ k : Nat, g ^ k ∈ factors L := by
          intro k
          induction k with
          | zero => simpa using one_factors H
          | succ k ih => simpa only [pow_succ] using factors_mul H P ih hg
        have he : g ^ (orderOf g - 1) * g = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (orderOf_pos g).ne')]
          exact pow_orderOf_eq_one g
        rw [← eq_inv_of_mul_eq_one_left he]
        exact hp _ }
  exact (Subgroup.closure_le S).mpr (show generators i ⊆ S from G)


open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

-- Expressions operate on raw payloads and have a typed interpretation on successful decodes.
private structure Read {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) where
  run : Bits → Bits
  poly : IsPolyTime run
  correct : ∀ {x a}, bitDecode x = some a → bitDecode (run x) = some (f a)

private structure Check {α : Type} [BitstringEncoding α] (P : α → Prop) where
  run : Bits → Bool
  poly : IsPolyTime run
  correct : ∀ {x a}, bitDecode x = some a → (run x = true ↔ P a)

private def Read.self {α : Type} [BitstringEncoding α] : Read (id : α → α) :=
  ⟨id, by
    have h : scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () = (id : Bits → Bits) := by
      funext s
      induction s with
      | nil => rfl
      | cons b s ih => simpa [scan, id] using congrArg (b :: ·) ih
    exact h ▸ polyScan _ _ _, fun h => h⟩

private def Read.first {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    Read (Prod.fst : α × β → α) :=
  ⟨firstFrame, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private def Read.second {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    Read (Prod.snd : α × β → β) :=
  ⟨afterFrame, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private def Read.thenRead {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ} (r : Read f) (s : Read g) :
    Read (g ∘ f) :=
  ⟨s.run ∘ r.run, r.poly.comp s.poly, fun h => s.correct (r.correct h)⟩

private def Read.const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (b : β) :
    Read (fun _ : α => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode _⟩

private theorem natValue {s : Bits} {n : Nat} (h : bitDecode s = some n) :
    decodeNat s = n :=
  Option.some.inj h

private def Read.succ {α : Type} [BitstringEncoding α] {f : α → Nat} (r : Read f) :
    Read (fun a => f a + 1) :=
  ⟨fun s => encodeNat (decodeNat (r.run s) + decodeNat (encodeNat 1)),
    polyEncodeAdd r.poly (polyConst _), fun h => by
      rw [natValue (r.correct h), decode_encodeNat]
      exact bitDecode_bitEncode _⟩

private theorem frameAt_default {β : Type} [BitstringEncoding β] {s j : Bits}
    {xs : List β} (h : bitDecode s = some xs) (hj : xs.length ≤ decodeNat j) :
    frameAt j s = [] := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [frameAt, hb]
  apply List.getD_eq_default
  rwa [← length_eq_of_mapM_eq_some bitDecode hm]

private def Read.atIndex {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {g : α → Nat} (r : Read f) (j : Read g) (d : β)
    (hd : bitDecode [] = some d) : Read (fun a => (f a).getD (g a) d) where
  run s := frameAt (j.run s) (r.run s)
  poly := polyFrameAt j.poly r.poly
  correct {x a} h := by
    have hj := natValue (j.correct h)
    by_cases hlt : g a < (f a).length
    · rw [List.getD_eq_getElem _ _ hlt]
      have he := frameAt_decode (r.correct h) (j := j.run x) (by rwa [hj])
      simpa only [hj] using he
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hlt),
        frameAt_default (r.correct h) (hj.symm ▸ Nat.le_of_not_gt hlt)]
      exact hd

private def Read.nth {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List (List β)} {g : α → Nat} (r : Read f) (j : Read g) :
    Read (fun a => (f a).getD (g a) []) :=
  r.atIndex j [] rfl

private def Read.valAt {α : Type} [BitstringEncoding α] {f : α → List Nat} {g : α → Nat}
    (r : Read f) (j : Read g) : Read (fun a => (f a).getD (g a) 0) :=
  r.atIndex j 0 rfl

private def Check.eqNat {α : Type} [BitstringEncoding α] {f g : α → Nat}
    (r : Read f) (s : Read g) : Check (fun a => f a = g a) :=
  ⟨fun x => decide (decodeNat (r.run x) = decodeNat (s.run x)),
    polyNatEq r.poly s.poly, fun h => by rw [natValue (r.correct h), natValue (s.correct h),
      decide_eq_true_eq]⟩

private def Check.lt {α : Type} [BitstringEncoding α] {f g : α → Nat}
    (r : Read f) (s : Read g) : Check (fun a => f a < g a) :=
  ⟨fun x => decide (decodeNat (r.run x) < decodeNat (s.run x)),
    polyNatLt r.poly s.poly, fun h => by rw [natValue (r.correct h), natValue (s.correct h),
      decide_eq_true_eq]⟩

private def Check.count {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {g : α → Nat} (r : Read f) (s : Read g) :
    Check (fun a => (f a).length = g a) :=
  ⟨fun x => frameCountEq (s.run x) (r.run x), polyFrameCountEq s.poly r.poly,
    fun h => by rw [frameCountEq_decode (r.correct h), natValue (s.correct h), decide_eq_true_eq]⟩

private def Check.both {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Check P) (q : Check Q) : Check (fun a => P a ∧ Q a) :=
  ⟨fun x => p.run x && q.run x, combine Bool.and p.poly q.poly,
    fun h => by rw [Bool.and_eq_true, p.correct h, q.correct h]⟩

private def Check.either {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Check P) (q : Check Q) : Check (fun a => P a ∨ Q a) :=
  ⟨fun x => p.run x || q.run x, combine Bool.or p.poly q.poly,
    fun h => by rw [Bool.or_eq_true, p.correct h, q.correct h]⟩

private def Check.neg {α : Type} [BitstringEncoding α] {P : α → Prop}
    (p : Check P) : Check (fun a => ¬ P a) :=
  ⟨fun x => !p.run x, polyNotB p.poly,
    fun h => by
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      exact not_congr (p.correct h)⟩

private def Check.implies {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Check P) (q : Check Q) : Check (fun a => P a → Q a) :=
  let r := p.neg.either q
  ⟨r.run, r.poly, fun h => by
    classical
    rw [r.correct h]
    tauto⟩

private theorem decodePack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode (α := α) u, bitDecode (α := β) v with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp only [undelimit_delimit, hx, hy]

private def Check.every {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} (r : Read f) {P : α × β → Prop} (p : Check P) :
    Check (fun a => ∀ b ∈ f a, P (a, b)) where
  run x := allF (fun c v => p.run (delimit c ++ v)) x (r.run x)
  poly := polyAllF (P := fun c v => p.run (delimit c ++ v))
    ((polyPack polyFirstFrame polyAfterFrame).comp p.poly) (Read.self (α := α)).poly r.poly
  correct {x a} h := by
    classical
    have hd : ∀ y b, bitDecode y = some b → p.run (delimit x ++ y) = decide (P (a, b)) := by
      intro y b hb
      have hc := decodePack h hb
      by_cases hP : P (a, b)
      · simp [hP, (p.correct hc).2 hP]
      · simp [hP, Bool.eq_false_iff.mpr (mt (p.correct hc).1 hP)]
    rw [allF_decode (r.correct h) hd]
    simp

private def Check.someEntry {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} (r : Read f) {P : α × β → Prop} (p : Check P) :
    Check (fun a => ∃ b ∈ f a, P (a, b)) := by
  classical
  have q := (Check.every r p.neg).neg
  exact ⟨q.run, q.poly, fun h => by
    simpa only [not_forall, not_imp, not_not, exists_prop] using q.correct h⟩

private def Check.congr {α : Type} [BitstringEncoding α] {P Q : α → Prop}
    (p : Check P) (h : ∀ a, P a ↔ Q a) : Check Q :=
  ⟨p.run, p.poly, fun hd => (p.correct hd).trans (h _)⟩

private def Check.le {α : Type} [BitstringEncoding α] {f g : α → Nat}
    (r : Read f) (s : Read g) : Check (fun a => f a ≤ g a) :=
  (Check.lt s r).neg.congr fun _ => Nat.not_lt

private def Check.member {α : Type} [BitstringEncoding α] {f : α → List Nat} {g : α → Nat}
    (r : Read f) (s : Read g) : Check (fun a => g a ∈ f a) := by
  refine (Check.someEntry r (Check.eqNat Read.second (Read.first.thenRead s))).congr ?_
  intro a
  simp

private def Read.left {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → γ} (r : Read f) : Read (fun a : α × β => f a.1) :=
  Read.first.thenRead r

-- The verifier ranges only over frames that occur in the input or certificate.
private abbrev Images := List Nat
private abbrev Tables := List (List Images)
private abbrev Trace := List Images
private abbrev Certificate := Images × Nat × Images × Tables × List Trace
private abbrev Input := PermutationGroupBaseInstance × Certificate

private def valueAt (p : Images) (x : Nat) : Nat := p.getD x 0

private def identityOn (D p : Images) : Prop :=
  ∀ x ∈ D, valueAt p x = x

private def productOn (D p q r : Images) : Prop :=
  ∀ x ∈ D, valueAt r x = valueAt p (valueAt q x)

private def validOn (n : Nat) (D p : Images) : Prop :=
  p.length = n ∧ ∀ x ∈ D, valueAt p x < n ∧
    ∀ y ∈ D, valueAt p x = valueAt p y → x = y

private def checkIdentity {α : Type} [BitstringEncoding α] {D p : α → Images}
    (d : Read D) (r : Read p) : Check (fun a => identityOn (D a) (p a)) :=
  Check.every d (Check.eqNat (r.left.valAt Read.second) Read.second)

private def checkProduct {α : Type} [BitstringEncoding α] {D p q r : α → Images}
    (d : Read D) (s : Read p) (t : Read q) (u : Read r) :
    Check (fun a => productOn (D a) (p a) (q a) (r a)) :=
  Check.every d (Check.eqNat (u.left.valAt Read.second)
    (s.left.valAt (t.left.valAt Read.second)))

private def checkValid {α : Type} [BitstringEncoding α] {n : α → Nat} {D p : α → Images}
    (N : Read n) (d : Read D) (r : Read p) : Check (fun a => validOn (n a) (D a) (p a)) :=
  (Check.count r N).both <| Check.every d <|
    let x := Read.second (α := α) (β := Nat)
    let v := r.left.valAt x
    (Check.lt v N.left).both <| Check.every d.left <|
      (Check.eqNat v.left (r.left.left.valAt Read.second)).implies
        (Check.eqNat x.left Read.second)

private def domain (n : Nat) (D : Images) : Prop :=
  D.length = n ∧ 0 ∈ D ∧ identityOn D D ∧
    ∀ x ∈ D, x < n ∧ (x + 1 < n → x + 1 ∈ D)

private def checkDomain {α : Type} [BitstringEncoding α] {n : α → Nat} {D : α → Images}
    (N : Read n) (d : Read D) : Check (fun a => domain (n a) (D a)) :=
  (Check.count d N).both <|
    (Check.member d (Read.const 0)).both <|
      (checkIdentity d d).both <| Check.every d <|
        let x := Read.second (α := α) (β := Nat)
        (Check.lt x N.left).both <|
          (Check.lt x.succ N.left).implies (Check.member d.left x.succ)

private def traceOK (D : Images) (k : Nat) (T : Tables) (R : Trace) : Prop :=
  identityOn D (R.getD k []) ∧
    ∀ j ∈ D, j < k → ∃ t ∈ T.getD j [],
      productOn D t (R.getD (j + 1) []) (R.getD j [])

private def checkTrace {α : Type} [BitstringEncoding α] {D : α → Images} {k : α → Nat}
    {T : α → Tables} {R : α → Trace} (d : Read D) (K : Read k) (ts : Read T)
    (rs : Read R) : Check (fun a => traceOK (D a) (k a) (T a) (R a)) :=
  (checkIdentity d (rs.nth K)).both <| Check.every d <|
    let j := Read.second (α := α) (β := Nat)
    (Check.lt j K.left).implies <| Check.someEntry (ts.left.nth j) <|
      checkProduct d.left.left Read.second (rs.left.left.nth j.succ.left)
        (rs.left.left.nth j.left)

private def hasTrace (D : Images) (W : List Trace) (p q : Images) : Prop :=
  ∃ R ∈ W, productOn D p q (R.getD 0 [])

private def checkHasTrace {α : Type} [BitstringEncoding α] {D p q : α → Images}
    {W : α → List Trace} (d : Read D) (ws : Read W) (s : Read p) (t : Read q) :
    Check (fun a => hasTrace (D a) (W a) (p a) (q a)) :=
  Check.someEntry ws (checkProduct d.left s.left t.left (Read.second.nth (Read.const 0)))

private def tableOK (n : Nat) (D : Images) (k : Nat) (B : Images) (T : Tables) : Prop :=
  B.length = k ∧ T.length = k ∧
    ∀ j ∈ D, j < k →
      valueAt B j < n ∧
      (∃ t ∈ T.getD j [], identityOn D t) ∧
      (∀ t ∈ T.getD j [], validOn n D t ∧ (valueAt t (valueAt B j) = valueAt B j →
        identityOn D t)) ∧
      ∀ l ∈ D, j < l ∧ l < k → ∀ t ∈ T.getD l [], valueAt t (valueAt B j) = valueAt B j

private def checkTable {α : Type} [BitstringEncoding α] {n k : α → Nat}
    {D B : α → Images} {T : α → Tables} (N : Read n) (d : Read D) (K : Read k)
    (base : Read B) (ts : Read T) : Check (fun a => tableOK (n a) (D a) (k a) (B a) (T a)) :=
  (Check.count base K).both <| (Check.count ts K).both <| Check.every d <|
    let j := Read.second (α := α) (β := Nat)
    let b := base.left.valAt j
    let reps := ts.left.nth j
    (Check.lt j K.left).implies <| (Check.lt b N.left).both <|
      (Check.someEntry reps (checkIdentity d.left.left Read.second)).both <|
      (Check.every reps <|
        (checkValid N.left.left d.left.left Read.second).both <|
          (Check.eqNat (Read.second.valAt b.left) b.left).implies
            (checkIdentity d.left.left Read.second)).both <|
      Check.every d.left <|
        let l := Read.second (β := Nat)
        ((Check.lt j.left l).both (Check.lt l K.left.left)).implies <|
          Check.every (ts.left.left.nth l) (Check.eqNat (Read.second.valAt b.left.left) b.left.left)

private def pairTraces (D : Images) (k : Nat) (T : Tables) (W : List Trace) : Prop :=
  ∀ j ∈ D, j < k → ∀ l ∈ D, l < k → ∀ p ∈ T.getD j [], ∀ q ∈ T.getD l [],
    hasTrace D W p q

private def checkPairs {α : Type} [BitstringEncoding α] {k : α → Nat}
    {D : α → Images} {T : α → Tables} {W : α → List Trace}
    (K : Read k) (d : Read D) (ts : Read T) (ws : Read W) :
    Check (fun a => pairTraces (D a) (k a) (T a) (W a)) :=
  Check.every d <|
    let j := Read.second (α := α) (β := Nat)
    (Check.lt j K.left).implies <| Check.every d.left <|
      let l := Read.second (β := Nat)
      (Check.lt l K.left.left).implies <| Check.every (ts.left.left.nth j.left) <|
        let p := Read.second (β := Images)
        Check.every (ts.left.left.left.nth l.left) <|
          checkHasTrace d.left.left.left.left ws.left.left.left.left p.left Read.second

private def passes (a : Input) : Prop :=
  let (n, gs, bound) := a.1
  let (D, k, B, T, W) := a.2
  (0 < bound ∧ bound ≤ n) ∧ (gs.length = 0 ∨
    domain n D ∧ k ≤ bound ∧ tableOK n D k B T ∧
      (∀ R ∈ W, traceOK D k T R) ∧ pairTraces D k T W ∧
      ∀ g ∈ gs, g.length = n ∧ hasTrace D W g D)

private def checkCertificate : Check passes :=
  let i : Read (Prod.fst : Input → _) := Read.first
  let w : Read (Prod.snd : Input → _) := Read.second
  let n := i.thenRead Read.first
  let gs := (i.thenRead Read.second).thenRead Read.first
  let bound := (i.thenRead Read.second).thenRead Read.second
  let d := w.thenRead Read.first
  let rest := w.thenRead Read.second
  let k := rest.thenRead Read.first
  let tail := rest.thenRead Read.second
  let base := tail.thenRead Read.first
  let ts := (tail.thenRead Read.second).thenRead Read.first
  let ws := (tail.thenRead Read.second).thenRead Read.second
  ((Check.lt (Read.const 0) bound).both (Check.le bound n)).both <|
    (Check.count gs (Read.const 0)).either <|
      (checkDomain n d).both <| (Check.le k bound).both <|
      (checkTable n d k base ts).both <|
      (Check.every ws (checkTrace d.left k.left ts.left Read.second)).both <|
      (checkPairs k d ts ws).both <| Check.every gs <|
        (Check.count Read.second n.left).both <|
          checkHasTrace d.left ws.left Read.second d.left


-- Interpret image lists and trace steps as permutations.
private theorem domain_coverage {n : Nat} {D : Images} (h : domain n D) {x : Nat}
    (hx : x < n) : x ∈ D := by
  induction x with
  | zero => exact h.2.1
  | succ x ih =>
    exact (h.2.2.2 x (ih (by omega))).2 (by omega)

private theorem range_value {n x : Nat} (h : x < n) : valueAt (List.range n) x = x := by
  rw [valueAt, List.getD_eq_getElem _ _ (by simpa using h : x < (List.range n).length)]
  exact List.getElem_range _

private theorem domain_eq_range {n : Nat} {D : Images} (h : domain n D) : D = List.range n := by
  apply List.ext_getElem
  · simpa using h.1
  · intro x hx hr
    have hx' : x < n := by simpa using hr
    have he := h.2.2.1 x (domain_coverage h hx')
    rw [valueAt, List.getD_eq_getElem _ _ hx] at he
    simpa only [List.getElem_range] using he

private theorem range_domain {n : Nat} (hn : 0 < n) : domain n (List.range n) := by
  refine ⟨List.length_range, by simpa using hn, ?_, ?_⟩
  · exact fun _ hx => range_value (List.mem_range.mp hx)
  · exact fun _ hx => ⟨List.mem_range.mp hx, fun hs => List.mem_range.mpr hs⟩

private def images {n : Nat} (g : Perm n) : Images := List.ofFn fun x => (g x).val

private theorem images_length {n : Nat} (g : Perm n) : (images g).length = n := by
  simp [images]

private theorem images_value {n : Nat} (g : Perm n) (x : Fin n) :
    valueAt (images g) x.val = (g x).val := by
  have hx : x.val < (images g).length := by rw [images_length]; exact x.isLt
  rw [valueAt, List.getD_eq_getElem _ _ hx]
  simp [images]

private theorem images_perm {n : Nat} (g : Perm n) : (images g).Perm (List.range n) := by
  have h := Equiv.Perm.ofFn_comp_perm g (fun x : Fin n => x.val)
  have hr : (List.ofFn fun x : Fin n => x.val) = List.range n := by
    apply List.ext_getElem (by simp)
    simp
  simpa only [images, Function.comp_def, hr] using h

private def represents {n : Nat} (p : Images) (g : Perm n) : Prop :=
  ∀ x : Fin n, valueAt p x.val = (g x).val

private theorem images_unique {n : Nat} {p : Images} {g : Perm n}
    (h : represents p g) (hp : p.length = n) : p = images g := by
  apply List.ext_getElem (hp.trans (images_length g).symm)
  intro x hx hx'
  let y : Fin n := ⟨x, hp ▸ hx⟩
  have he : p.getD x 0 = (images g).getD x 0 := (h y).trans (images_value g y).symm
  rwa [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hx'] at he

private theorem matches_unique {n : Nat} {p : Images} {g h : Perm n}
    (hg : represents p g) (hh : represents p h) : g = h := by
  apply Equiv.ext
  intro x
  exact Fin.ext ((hg x).symm.trans (hh x))

private theorem valid_images {n : Nat} (g : Perm n) : validOn n (List.range n) (images g) := by
  refine ⟨images_length _, ?_⟩
  intro x hx
  let u : Fin n := ⟨x, List.mem_range.mp hx⟩
  rw [images_value g u]
  refine ⟨(g u).isLt, fun y hy he => ?_⟩
  let v : Fin n := ⟨y, List.mem_range.mp hy⟩
  rw [images_value g v] at he
  exact congrArg Fin.val (g.injective (Fin.ext he))

private noncomputable def readPerm {n : Nat} {p : Images} (h : validOn n (List.range n) p) :
    Perm n := by
  let f (x : Fin n) : Fin n := ⟨valueAt p x.val, (h.2 _ (List.mem_range.mpr x.isLt)).1⟩
  have hf : Function.Injective f := fun x y he => Fin.ext <|
    (h.2 _ (List.mem_range.mpr x.isLt)).2 _ (List.mem_range.mpr y.isLt) (congrArg Fin.val he)
  exact Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩

private theorem readPerm_matches {n : Nat} {p : Images} (h : validOn n (List.range n) p) :
    represents p (readPerm h) :=
  fun _ => rfl

private theorem perm_exists {n : Nat} {p : Images} (h : p.Perm (List.range n)) :
    ∃ g : Perm n, represents p g := by
  have hp : p.length = n := by simpa using h.length_eq
  have hf : p.Nodup := h.nodup_iff.mpr (List.nodup_range)
  have hv : validOn n (List.range n) p := by
    refine ⟨hp, fun x hx => ?_⟩
    have xlt : x < p.length := hp.symm ▸ List.mem_range.mp hx
    rw [valueAt, List.getD_eq_getElem _ _ xlt]
    refine ⟨List.mem_range.mp (h.mem_iff.mp (List.getElem_mem xlt)), fun y hy he => ?_⟩
    have ylt : y < p.length := hp.symm ▸ List.mem_range.mp hy
    rw [valueAt, List.getD_eq_getElem _ _ ylt] at he
    exact (hf.getElem_inj_iff).mp he
  exact ⟨readPerm hv, readPerm_matches hv⟩

private theorem identity_matches {n : Nat} {p : Images} (h : identityOn (List.range n) p) :
    represents p (1 : Perm n) :=
  fun x => h x.val (List.mem_range.mpr x.isLt)

private theorem product_matches {n : Nat} {p q r : Images} {g h : Perm n}
    (hp : represents p g) (hq : represents q h) (hr : productOn (List.range n) p q r) :
    represents r (g * h) := by
  intro x
  rw [hr _ (List.mem_range.mpr x.isLt), hq x, hp (h x)]
  rfl

private theorem matches_productOn {n : Nat} {p q r : Images} {g h : Perm n}
    (hp : represents p g) (hq : represents q h) (hr : represents r (g * h)) :
    productOn (List.range n) p q r := by
  intro x hx
  let u : Fin n := ⟨x, List.mem_range.mp hx⟩
  rw [hq u, hp (h u)]
  exact hr u

private theorem range_matches (n : Nat) : represents (List.range n) (1 : Perm n) :=
  fun x => range_value x.isLt

private noncomputable def chooseRep {n : Nat} (H : Subgroup (Perm n)) (b y : Fin n) :
    Perm n := by
  classical
  exact if y = b then 1 else if h : ∃ g ∈ H, g b = y then h.choose else 1

private theorem chooseRep_mem {n : Nat} (H : Subgroup (Perm n)) (b y : Fin n) :
    chooseRep H b y ∈ H := by
  unfold chooseRep
  split
  · exact H.one_mem
  · split
    · exact (Classical.choose_spec ‹∃ g ∈ H, g b = y›).1
    · exact H.one_mem

private theorem chooseRep_image {n : Nat} (H : Subgroup (Perm n)) (b y : Fin n)
    (h : ∃ g ∈ H, g b = y) : chooseRep H b y b = y := by
  unfold chooseRep
  split
  · rename_i he
    subst y
    rfl
  · exact h.choose_spec.2

private theorem chooseRep_fixed {n : Nat} (H : Subgroup (Perm n)) (b y : Fin n)
    (h : chooseRep H b y b = b) : chooseRep H b y = 1 := by
  by_cases hb : y = b
  · simp [chooseRep, hb]
  · by_cases hy : ∃ g ∈ H, g b = y
    · exact (hb ((chooseRep_image H b y hy).symm.trans h)).elim
    · simp [chooseRep, hb, hy]

private def stabilize {n : Nat} (H : Subgroup (Perm n)) (b : Fin n) :
    Subgroup (Perm n) := H ⊓ MulAction.stabilizer (Perm n) b

private noncomputable def buildLevels {n : Nat} (H : Subgroup (Perm n)) :
    List (Fin n) → List (Level n)
  | [] => []
  | b :: B => (b, List.ofFn (chooseRep H b)) :: buildLevels (stabilize H b) B

private theorem buildLevels_points {n : Nat} (H : Subgroup (Perm n)) (B : List (Fin n)) :
    (buildLevels H B).map Prod.fst = B := by
  induction B generalizing H with
  | nil => rfl
  | cons b B ih => simp [buildLevels, ih]

private theorem buildLevels_width {n : Nat} (H : Subgroup (Perm n)) (B : List (Fin n))
    (l : Level n) (hl : l ∈ buildLevels H B) : l.2.length = n := by
  induction B generalizing H with
  | nil => simp [buildLevels] at hl
  | cons b B ih =>
    rcases List.mem_cons.mp hl with rfl | hl
    · simp
    · exact ih _ hl

private theorem buildLevels_mem {n : Nat} (H : Subgroup (Perm n)) (B : List (Fin n))
    (l : Level n) (hl : l ∈ buildLevels H B) (t : Perm n) (ht : t ∈ l.2) : t ∈ H := by
  induction B generalizing H with
  | nil => simp [buildLevels] at hl
  | cons b B ih =>
    rcases List.mem_cons.mp hl with rfl | hl
    · obtain ⟨y, rfl⟩ := List.mem_ofFn.mp ht
      exact chooseRep_mem H b y
    · exact (ih _ hl).1

private theorem buildLevels_triangular {n : Nat} (H : Subgroup (Perm n)) (B : List (Fin n)) :
    triangular (buildLevels H B) := by
  induction B generalizing H with
  | nil => trivial
  | cons b B ih =>
    refine ⟨List.mem_ofFn.mpr ⟨b, by simp [chooseRep]⟩, ?_, ?_, ih _⟩
    · intro t ht he
      obtain ⟨y, rfl⟩ := List.mem_ofFn.mp ht
      exact chooseRep_fixed H b y he
    · intro l hl t ht
      exact (buildLevels_mem _ B l hl t ht).2

private theorem factors_buildLevels {n : Nat} (H : Subgroup (Perm n)) (B : List (Fin n))
    (hB : ∀ g ∈ H, (∀ b ∈ B, g b = b) → g = 1) {g : Perm n} (hg : g ∈ H) :
    g ∈ factors (buildLevels H B) := by
  induction B generalizing H g with
  | nil => exact hB g hg (by simp)
  | cons b B ih =>
    let t := chooseRep H b (g b)
    have ht : t ∈ H := chooseRep_mem H b (g b)
    have he : t b = g b := chooseRep_image H b (g b) ⟨g, hg, rfl⟩
    have hq : t⁻¹ * g ∈ stabilize H b := by
      refine ⟨H.mul_mem (H.inv_mem ht) hg, ?_⟩
      change t.symm (g b) = b
      rw [← he, Equiv.symm_apply_apply]
    refine ⟨t, List.mem_ofFn.mpr ⟨g b, rfl⟩, t⁻¹ * g, ih _ ?_ hq, ?_⟩
    · intro p hp hfix
      exact hB p hp.1 (fun c hc => (List.mem_cons.mp hc).elim
        (fun h => h.symm ▸ hp.2) (hfix c))
    · simp [← mul_assoc]


private def levelPoints {n : Nat} (L : List (Level n)) : Images :=
  L.map fun l => l.1.val

private def levelTables {n : Nat} (L : List (Level n)) : Tables :=
  L.map fun l => l.2.map images

private theorem point_at {n : Nat} {L : List (Level n)} {j : Nat} (hj : j < L.length) :
    valueAt (levelPoints L) j = L[j].1.val := by
  rw [valueAt, List.getD_eq_getElem _ _ (by simpa [levelPoints] using hj :
    j < (levelPoints L).length)]
  exact List.getElem_map _

private theorem table_at {n : Nat} {L : List (Level n)} {j : Nat} (hj : j < L.length) :
    (levelTables L).getD j [] = L[j].2.map images := by
  rw [List.getD_eq_getElem _ _ (by simpa [levelTables] using hj :
    j < (levelTables L).length)]
  exact List.getElem_map _

private theorem triangular_index {n : Nat} (L : List (Level n)) :
    triangular L ↔ ∀ j (hj : j < L.length),
      1 ∈ L[j].2 ∧ (∀ t ∈ L[j].2, t L[j].1 = L[j].1 → t = 1) ∧
      ∀ l (hl : l < L.length), j < l → ∀ t ∈ L[l].2, t L[j].1 = L[j].1 := by
  induction L with
  | nil => simp [triangular]
  | cons a L ih =>
    obtain ⟨b, T⟩ := a
    constructor
    · intro h j hj
      cases j with
      | zero =>
        refine ⟨h.1, h.2.1, ?_⟩
        intro l hl hjl t ht
        cases l with
        | zero => omega
        | succ l =>
          exact h.2.2.1 _ (List.getElem_mem (by simpa using hl : l < L.length)) t ht
      | succ j =>
        obtain ⟨h₁, h₂, h₃⟩ := ih.mp h.2.2.2 j (by simpa using hj)
        refine ⟨h₁, h₂, ?_⟩
        intro l hl hjl t ht
        cases l with
        | zero => omega
        | succ l => exact h₃ l (by simpa using hl) (by omega) t ht
    · intro h
      obtain ⟨h₁, h₂, h₃⟩ := h 0 (by simp)
      refine ⟨h₁, h₂, ?_, ih.mpr ?_⟩
      · intro l hl t ht
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
        exact h₃ (j + 1) (by simp; omega) (by omega) t ht
      · intro j hj
        obtain ⟨hj₁, hj₂, hj₃⟩ := h (j + 1) (by simp; omega)
        exact ⟨hj₁, hj₂, fun l hl hjl => hj₃ (l + 1) (by simp; omega) (by omega)⟩

private theorem rows_read {n : Nat} (rs : List Images)
    (h : ∀ t ∈ rs, validOn n (List.range n) t) : ∃ ps : List (Perm n), rs = ps.map images := by
  induction rs with
  | nil => exact ⟨[], rfl⟩
  | cons r rs ih =>
    have hr := h r (List.mem_cons_self ..)
    obtain ⟨ps, hp⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact ⟨readPerm hr :: ps, congrArg₂ List.cons (images_unique (readPerm_matches hr) hr.1) hp⟩

private theorem table_read {n k : Nat} {B : Images} {T : Tables} (hk : k ≤ n)
    (h : tableOK n (List.range n) k B T) :
    ∃ L : List (Level n), B = levelPoints L ∧ T = levelTables L ∧ L.length = k := by
  classical
  have specs (j : Fin k) := h.2.2 j (List.mem_range.mpr (j.isLt.trans_le hk)) j.isLt
  have hrows (j : Fin k) : ∃ ps : List (Perm n), T.getD j [] = ps.map images :=
    rows_read _ (fun t ht => (specs j).2.2.1 t ht |>.1)
  let L : List (Level n) := List.ofFn fun j : Fin k =>
    (⟨valueAt B j, (specs j).1⟩, (hrows j).choose)
  have hL : L.length = k := List.length_ofFn
  refine ⟨L, ?_, ?_, hL⟩
  · apply List.ext_getElem (by simpa [levelPoints, hL] using h.1)
    intro j hj hL'
    have hj' : j < k := h.1 ▸ hj
    simp only [levelPoints, List.getElem_map, L, List.getElem_ofFn]
    rw [valueAt, List.getD_eq_getElem _ _ hj]
  · apply List.ext_getElem (by simpa [levelTables, hL] using h.2.1)
    intro j hj hL'
    have hj' : j < k := h.2.1 ▸ hj
    simp only [levelTables, List.getElem_map, L, List.getElem_ofFn]
    rw [← (hrows ⟨j, hj'⟩).choose_spec, List.getD_eq_getElem _ _ hj]

private theorem table_triangular {n : Nat} {L : List (Level n)} (hk : L.length ≤ n) :
    tableOK n (List.range n) L.length (levelPoints L) (levelTables L) ↔ triangular L := by
  rw [triangular_index]
  constructor
  · intro h j hj
    have hrow := h.2.2 j (List.mem_range.mpr (hj.trans_le hk)) hj
    rw [point_at hj, table_at hj] at hrow
    obtain ⟨t, ht, hfix⟩ := hrow.2.1
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have he := matches_unique (images_value s) (identity_matches hfix)
    refine ⟨he ▸ hs, ?_, ?_⟩
    · intro t ht hfix
      have hp := (hrow.2.2.1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)).2
      have hv : valueAt (images t) L[j].1.val = L[j].1.val := by
        rw [images_value, hfix]
      exact matches_unique (images_value t) (identity_matches (hp hv))
    · intro l hl hjl t ht
      have hp := hrow.2.2.2 l (List.mem_range.mpr (hl.trans_le hk)) ⟨hjl, hl⟩
      rw [table_at hl] at hp
      exact Fin.ext ((images_value t L[j].1).symm.trans
        (hp _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  · intro h
    refine ⟨by simp [levelPoints], by simp [levelTables], ?_⟩
    intro j _ hj
    rw [point_at hj, table_at hj]
    obtain ⟨h₁, h₂, h₃⟩ := h j hj
    refine ⟨L[j].1.isLt, ⟨images 1, List.mem_map.mpr ⟨1, h₁, rfl⟩, ?_⟩, ?_, ?_⟩
    · intro x hx
      exact images_value (1 : Perm n) ⟨x, List.mem_range.mp hx⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      refine ⟨valid_images s, fun hf => ?_⟩
      have he := h₂ s hs (Fin.ext ((images_value s L[j].1).symm.trans hf))
      subst s
      intro x hx
      exact images_value (1 : Perm n) ⟨x, List.mem_range.mp hx⟩
    · intro l _ hl t ht
      rw [table_at hl.2] at ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      rw [images_value, h₃ l hl.2 hl.1 s hs]

private theorem trace_read {n : Nat} (L : List (Level n)) (R : Trace) (a : Nat)
    (hend : identityOn (List.range n) (R.getD (a + L.length) []))
    (hstep : ∀ j (hj : j < L.length), ∃ t ∈ L[j].2,
      productOn (List.range n) (images t) (R.getD (a + j + 1) []) (R.getD (a + j) [])) :
    ∃ g ∈ factors L, represents (R.getD a []) g := by
  induction L generalizing a with
  | nil => exact ⟨1, rfl, identity_matches (by simpa using hend)⟩
  | cons h L ih =>
    obtain ⟨t, ht, hprod⟩ := hstep 0 (by simp)
    have he : a + (h :: L).length = a + 1 + L.length := by
      simp only [List.length_cons]
      omega
    obtain ⟨g, hg, hm⟩ := ih (a + 1) (he ▸ hend) (by
        intro j hj
        have hs := hstep j.succ (by simpa using hj)
        change ∃ t ∈ L[j].2, productOn (List.range n) (images t)
          (R.getD (a + (j + 1) + 1) []) (R.getD (a + (j + 1)) []) at hs
        have he' : a + (j + 1) = a + 1 + j := by omega
        simpa only [he'] using hs)
    exact ⟨t * g, ⟨t, ht, g, hg, rfl⟩, product_matches (images_value t) hm (by simpa using hprod)⟩

private theorem trace_sound {n : Nat} {L : List (Level n)} {R : Trace} (hk : L.length ≤ n)
    (h : traceOK (List.range n) L.length (levelTables L) R) :
    ∃ g ∈ factors L, represents (R.getD 0 []) g := by
  refine trace_read L R 0 (by simpa using h.1) ?_
  intro j hj
  obtain ⟨p, hp, hprod⟩ := h.2 j (List.mem_range.mpr (hj.trans_le hk)) hj
  rw [table_at hj] at hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  exact ⟨t, ht, by simpa using hprod⟩

private theorem trace_exists {n : Nat} {L : List (Level n)} {g : Perm n} (hg : g ∈ factors L) :
    ∃ R : Trace, R.length = L.length + 1 ∧ R.getD 0 [] = images g ∧
      traceOK (List.range n) L.length (levelTables L) R ∧
      ∀ r ∈ R, ∃ t : Perm n, r = images t := by
  induction L generalizing g with
  | nil =>
    have he : g = 1 := hg
    subst g
    refine ⟨[images 1], rfl, rfl, ⟨?_, by simp⟩, ?_⟩
    · intro x hx
      exact images_value (1 : Perm n) ⟨x, List.mem_range.mp hx⟩
    · intro r hr
      exact ⟨1, List.mem_singleton.mp hr⟩
  | cons h L ih =>
    obtain ⟨t, ht, u, hu, rfl⟩ := hg
    obtain ⟨R, hlen, hr, hok, hrows⟩ := ih hu
    refine ⟨images (t * u) :: R, by simp [hlen], rfl, ⟨?_, ?_⟩, ?_⟩
    · exact hok.1
    · intro j hj hj'
      cases j with
      | zero =>
        refine ⟨images t, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
        simpa only [List.getD_cons_succ, List.getD_cons_zero, hr] using
          matches_productOn (images_value t) (images_value u) (images_value (t * u))
      | succ j =>
        obtain ⟨p, hp, hprod⟩ := hok.2 j
          (List.mem_range.mpr (by have := List.mem_range.mp hj; omega)) (by simpa using hj')
        exact ⟨p, hp, hprod⟩
    · intro r hr'
      exact (List.mem_cons.mp hr').elim (fun h => ⟨_, h⟩) (hrows r)


-- Soundness and completeness of the certificate checks.
private theorem accepts_sound (i : PermutationGroupBaseInstance) (c : Certificate)
    (h : passes (i, c)) : WellFormed i ∧ PermutationGroupBaseFeasible i := by
  obtain ⟨n, gs, bound⟩ := i
  obtain ⟨D, k, B, T, W⟩ := c
  have h' : (0 < bound ∧ bound ≤ n) ∧ (gs.length = 0 ∨
      domain n D ∧ k ≤ bound ∧ tableOK n D k B T ∧
      (∀ R ∈ W, traceOK D k T R) ∧ pairTraces D k T W ∧
      ∀ g ∈ gs, g.length = n ∧ hasTrace D W g D) := h
  obtain ⟨hb, hz | ⟨hd, hk, ht, htrace, hpairs, hgens⟩⟩ := h'
  · have he : gs = [] := List.length_eq_zero_iff.mp hz
    subst gs
    refine ⟨⟨by simp, hb⟩, ∅, by simp, ?_⟩
    have hg : generators ((n, [], bound) : PermutationGroupBaseInstance) = ∅ := by
      ext t
      simp [generators]
    simp [group, hg]
  · have hD := domain_eq_range hd
    subst D
    obtain ⟨L, rfl, rfl, rfl⟩ := table_read (hk.trans hb.2) ht
    have hkn := hk.trans hb.2
    have H := (table_triangular hkn).mp ht
    have genTrace {p q : Images} {g s : Perm n} (hp : represents p g) (hq : represents q s)
        (he : hasTrace (List.range n) W p q) : g * s ∈ factors L := by
      obtain ⟨R, hr, hprod⟩ := he
      obtain ⟨t, ht, hm⟩ := trace_sound hkn (htrace R hr)
      exact matches_unique hm (product_matches hp hq hprod) ▸ ht
    have P : productsFactor L := by
      intro l hl m hm s hs t ht
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hm
      have he := hpairs j (List.mem_range.mpr (hj.trans_le hkn)) hj
        a (List.mem_range.mpr (ha.trans_le hkn)) ha
      rw [table_at hj, table_at ha] at he
      exact genTrace (images_value s) (images_value t)
        (he _ (List.mem_map.mpr ⟨s, hs, rfl⟩) _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    refine ⟨⟨?_, hb⟩, (L.map Prod.fst).toFinset, ?_, ?_⟩
    · intro g hg
      obtain ⟨R, hr, hprod⟩ := (hgens g hg).2
      obtain ⟨t, _, hm⟩ := trace_sound hkn (htrace R hr)
      have he : represents g t := by
        intro x
        have hval := hprod x.val (List.mem_range.mpr x.isLt)
        rw [range_value x.isLt, hm x] at hval
        exact hval.symm
      rw [images_unique he (hgens g hg).1]
      exact images_perm t
    · exact ((L.map Prod.fst).toFinset_card_le.trans (by simp)).trans hk
    · apply le_antisymm _ bot_le
      intro g hg
      apply Subgroup.mem_bot.mpr
      have hin : generators ((n, gs, bound) : PermutationGroupBaseInstance) ⊆ factors L := by
        rintro t ⟨p, hp, hm⟩
        have he := genTrace (g := t) (fun u => (hm u).symm) (range_matches n) (hgens p hp).2
        simpa using he
      exact factors_free H (group_le_factors H P hin hg.1) fun l hl =>
        (by
          have hf : g ∈ fixingSubgroup (Perm n) ((L.map Prod.fst).toFinset : Set (Fin n)) := hg.2
          rw [mem_fixingSubgroup_iff] at hf
          exact hf l.1 (by simpa using List.mem_map_of_mem (f := Prod.fst) hl))

private def emptyCertificate : Certificate := ([], 0, [], [], [])

private theorem empty_passes {n bound : Nat} (hb : 0 < bound ∧ bound ≤ n) :
    passes (((n, [], bound) : PermutationGroupBaseInstance), emptyCertificate) :=
  ⟨hb, Or.inl rfl⟩

private theorem complete_tables {i : PermutationGroupBaseInstance} (hw : WellFormed i)
    (hf : PermutationGroupBaseFeasible i) :
    ∃ (L : List (Level i.1)) (W : List Trace),
      passes (i, (List.range i.1, L.length, levelPoints L, levelTables L, W)) ∧
      L.length ≤ i.1 ∧ (∀ l ∈ L, l.2.length = i.1) ∧
      W.length = (L.length * i.1) ^ 2 + i.2.1.length ∧
      ∀ R ∈ W, R.length = L.length + 1 ∧ ∀ r ∈ R, ∃ g : Perm i.1, r = images g := by
  classical
  obtain ⟨B, hB, hbot⟩ := hf
  let L := buildLevels (group i) B.toList
  have hlen : L.length = B.card := by
    have h := congrArg List.length (buildLevels_points (group i) B.toList)
    simpa [L] using h
  have hk : L.length ≤ i.1 := hlen.le.trans (hB.trans hw.2.2)
  have hbase (g : Perm i.1) (hg : g ∈ group i) (hfix : ∀ b ∈ B.toList, g b = b) : g = 1 := by
    have ht : g ∈ group i ⊓ fixingSubgroup (Perm i.1) (B : Set (Fin i.1)) := by
      have hf : g ∈ fixingSubgroup (Perm i.1) (B : Set (Fin i.1)) := by
        rw [mem_fixingSubgroup_iff]
        exact fun b hb => hfix b (by simpa using hb)
      exact ⟨hg, hf⟩
    rwa [hbot, Subgroup.mem_bot] at ht
  let gTrace (g : Perm i.1) (hg : g ∈ group i) :=
    (trace_exists (factors_buildLevels _ _ hbase hg)).choose
  have gTraceSpec (g : Perm i.1) (hg : g ∈ group i) :=
    (trace_exists (factors_buildLevels _ _ hbase hg)).choose_spec
  let ps := L.flatMap Prod.snd
  have ps_mem (p : Perm i.1) (hp : p ∈ ps) : p ∈ group i := by
    obtain ⟨l, hl, hp⟩ := List.mem_flatMap.mp hp
    exact buildLevels_mem _ _ l hl p hp
  have gp (p : Images) (hp : p ∈ i.2.1) : ∃ g : Perm i.1, represents p g :=
    perm_exists (hw.1 p hp)
  let pairTrace (p q : {t // t ∈ ps}) :=
    gTrace (p.val * q.val) ((group i).mul_mem (ps_mem _ p.2) (ps_mem _ q.2))
  have gp_mem (p : {t // t ∈ i.2.1}) : (gp p.val p.2).choose ∈ group i :=
    Subgroup.subset_closure ⟨p.val, p.2, fun x => ((gp p.val p.2).choose_spec x).symm⟩
  let inputTrace (p : {t // t ∈ i.2.1}) := gTrace (gp p.val p.2).choose (gp_mem p)
  have pairTrace_head (p q : {t // t ∈ ps}) :
      (pairTrace p q).getD 0 [] = images (p.val * q.val) :=
    (gTraceSpec _ ((group i).mul_mem (ps_mem _ p.2) (ps_mem _ q.2))).2.1
  have inputTrace_head (p : {t // t ∈ i.2.1}) :
      (inputTrace p).getD 0 [] = images (gp p.val p.2).choose :=
    (gTraceSpec _ (gp_mem p)).2.1
  let W := (ps.attach.flatMap fun p => ps.attach.map (pairTrace p)) ++ i.2.1.attach.map inputTrace
  have Wspec (R : Trace) (hr : R ∈ W) :
      ∃ g, ∃ hg : g ∈ group i, R = gTrace g hg := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨p, _, hq⟩ := List.mem_flatMap.mp hr
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hq
      exact ⟨p.val * q.val, (group i).mul_mem (ps_mem _ p.2) (ps_mem _ q.2), rfl⟩
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
      exact ⟨(gp p.val p.2).choose, gp_mem p, rfl⟩
  have hwidth : ∀ l ∈ L, l.2.length = i.1 := buildLevels_width _ _
  refine ⟨L, W, ?_, hk, hwidth, ?_, ?_⟩
  · refine ⟨hw.2, Or.inr ⟨range_domain (hw.2.1.trans_le hw.2.2), hlen.le.trans hB,
      (table_triangular hk).mpr (buildLevels_triangular _ _), ?_, ?_, ?_⟩⟩
    · intro R hr
      obtain ⟨g, hg, rfl⟩ := Wspec R hr
      exact (gTraceSpec g hg).2.2.1
    · intro j _ hj a _ ha p hp q hq
      rw [table_at hj] at hp
      rw [table_at ha] at hq
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      let s' : {t // t ∈ ps} := ⟨s, List.mem_flatMap.mpr ⟨_, List.getElem_mem hj, hs⟩⟩
      let t' : {t // t ∈ ps} := ⟨t, List.mem_flatMap.mpr ⟨_, List.getElem_mem ha, ht⟩⟩
      refine ⟨pairTrace s' t', List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨s', List.mem_attach _ _, List.mem_map.mpr ⟨t', List.mem_attach _ _, rfl⟩⟩), ?_⟩
      rw [pairTrace_head]
      exact matches_productOn (images_value s) (images_value t) (images_value (s * t))
    · intro p hp
      have hpl : p.length = i.1 := by simpa using (hw.1 p hp).length_eq
      let p' : {t // t ∈ i.2.1} := ⟨p, hp⟩
      refine ⟨hpl, inputTrace p', List.mem_append_right _
        (List.mem_map.mpr ⟨p', List.mem_attach _ _, rfl⟩), ?_⟩
      let g := (gp p hp).choose
      rw [inputTrace_head]
      change productOn (List.range i.1) p (List.range i.1) (images g)
      have hmul : represents (images g) (g * 1) := by
        rw [mul_one]
        exact images_value g
      exact matches_productOn (gp p hp).choose_spec (range_matches i.1) hmul
  · have hps : ps.length = L.length * i.1 := by
      change (L.flatMap Prod.snd).length = _
      rw [List.length_flatMap]
      have he : L.map (fun l => l.2.length) = List.replicate L.length i.1 :=
        List.map_eq_replicate_iff.mpr hwidth
      rw [he]
      simp [Nat.mul_comm]
    have hcount : (ps.attach.flatMap fun p => ps.attach.map (pairTrace p)).length =
        ps.length * ps.length := by
      rw [List.length_flatMap]
      simp [List.map_const']
    simp [W, hcount, hps, pow_two]
  · intro R hr
    obtain ⟨g, hg, rfl⟩ := Wspec R hr
    exact ⟨(gTraceSpec g hg).1, (gTraceSpec g hg).2.2.2⟩


-- Bounds for the framed certificate encoding.
private theorem encodeList_le {α : Type} [BitstringEncoding α] (L : List α) {a b : Nat}
    (ha : L.length ≤ a) (hb : ∀ t ∈ L, (bitEncode t).length ≤ b) :
    (bitEncode L).length ≤ a * (2 * b + 1) := by
  suffices h : (bitEncode L).length ≤ L.length * (2 * b + 1) from
    h.trans (Nat.mul_le_mul_right _ ha)
  clear ha
  induction L with
  | nil =>
    change 0 ≤ _
    exact Nat.zero_le _
  | cons t L ih =>
    change (delimit (bitEncode t) ++ bitEncode L).length ≤ _
    have h₁ := hb t (List.mem_cons_self ..)
    have h₂ := ih fun u hu => hb u (List.mem_cons_of_mem _ hu)
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem encodedCertificate_length (D : Images) (k : Nat) (B : Images) (T : Tables)
    (W : List Trace) :
    (bitEncode ((D, k, B, T, W) : Certificate)).length =
      2 * (bitEncode D).length + 2 * (bitEncode k).length + 2 * (bitEncode B).length +
      2 * (bitEncode T).length + (bitEncode W).length + 4 := by
  have pairLength {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
      (a : α) (b : β) :
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
    change (delimit (bitEncode a) ++ bitEncode b).length = _
    simp only [List.length_append, length_delimit]
  simp only [pairLength]
  omega

private def widthBound (m : Nat) : Nat := m * (2 * m + 1)
private def traceBound (m : Nat) : Nat := m * (2 * widthBound m + 1)
private def tablesBound (m : Nat) : Nat := m * (2 * traceBound m + 1)
private def certificateBound (m : Nat) : Nat :=
  6 * widthBound m + 2 * tablesBound m + (m ^ 4 + m) * (2 * traceBound m + 1) + 4

private theorem encodeCertificate_le {n m : Nat} {L : List (Level n)} {W : List Trace}
    (hn : n < m) (hk : L.length ≤ n) (ht : ∀ l ∈ L, l.2.length = n)
    (hw : W.length ≤ m ^ 4 + m)
    (hr : ∀ R ∈ W, R.length = L.length + 1 ∧ ∀ r ∈ R, ∃ g : Perm n, r = images g) :
    (bitEncode ((List.range n, L.length, levelPoints L, levelTables L, W) : Certificate)).length ≤
      certificateBound m := by
  have rowBound (r : Images) (hlen : r.length ≤ m) (hval : ∀ a ∈ r, a < m) :
      (bitEncode r).length ≤ widthBound m := bounded_nat_list_encode_length_le r m hlen hval
  have hval (g : Perm n) (a : Nat) (ha : a ∈ images g) : a < m := by
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp ha
    exact (g x).isLt.trans hn
  have hd := rowBound (List.range n) (by simpa using hn.le)
    (fun a ha => (List.mem_range.mp ha).trans hn)
  have hb := rowBound (levelPoints L) (by simpa [levelPoints] using hk.trans hn.le) (by
    intro b hb
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hb
    exact l.1.isLt.trans hn)
  have hk' : (bitEncode L.length).length ≤ widthBound m := by
    have h := rowBound [L.length] (by simp; omega) (by simp; omega)
    change (delimit (bitEncode L.length) ++ ([] : Bits)).length ≤ _ at h
    simp only [List.append_nil, length_delimit] at h
    omega
  have ht' : (bitEncode (levelTables L)).length ≤ tablesBound m := by
    apply encodeList_le _ (by simpa [levelTables] using hk.trans hn.le)
    intro row hrow
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hrow
    apply encodeList_le _ (by simpa [ht _ hl] using hn.le)
    intro p hp
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
    exact rowBound _ ((images_length g).le.trans hn.le) (hval _)
  have hw' : (bitEncode W).length ≤ (m ^ 4 + m) * (2 * traceBound m + 1) := by
    apply encodeList_le _ hw
    intro R hR
    obtain ⟨hlen, hrows⟩ := hr R hR
    apply encodeList_le _ (by omega)
    intro r hr'
    obtain ⟨g, rfl⟩ := hrows r hr'
    exact rowBound _ ((images_length g).le.trans hn.le) (hval _)
  rw [encodedCertificate_length, certificateBound]
  omega

private theorem instance_size {x : Bits} {n k : Nat} {gs : List Images}
    (hx : bitDecode x = some ((n, gs, k) : PermutationGroupBaseInstance))
    (hw : WellFormed ((n, gs, k) : PermutationGroupBaseInstance)) (hne : gs ≠ []) :
    n ≤ x.length ∧ gs.length ≤ x.length := by
  obtain ⟨p, r, hp, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨g, s, hg, hgs, _⟩ := decoded_pair_parts hr
  have hs : g.length ≤ x.length := by
    rw [hp, hg]
    simp only [List.length_append, length_delimit]
    omega
  refine ⟨?_, (decoded_list_length_le hgs).trans hs⟩
  obtain ⟨row, hrs⟩ := List.exists_mem_of_ne_nil gs hne
  have hlen : row.length = n := by simpa using (hw.1 row hrs).length_eq
  have hsum := sum_le_of_decode (fun u : Images => u.length)
    (fun _ _ hu => decoded_list_length_le hu) hgs
  have hrow : row.length ≤ (gs.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨row, hrs, rfl⟩)
  exact hlen ▸ hrow.trans (hsum.trans hs)

private theorem short_complete {x : Bits} {i : PermutationGroupBaseInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : PermutationGroupBaseFeasible i) :
    ∃ c : Certificate, passes (i, c) ∧ (bitEncode c).length ≤ certificateBound (x.length + 1) := by
  obtain ⟨n, gs, k⟩ := i
  by_cases he : gs = []
  · subst gs
    refine ⟨emptyCertificate, empty_passes hw.2, ?_⟩
    simp only [emptyCertificate, encodedCertificate_length]
    change 4 ≤ certificateBound (x.length + 1)
    unfold certificateBound
    omega
  · obtain ⟨hn, hgs⟩ := instance_size hx hw he
    obtain ⟨L, W, hp, hk, ht, hwl, hr⟩ := complete_tables hw hf
    let m := x.length + 1
    have hm : n < m := by omega
    have hprod : L.length * n ≤ m * m := Nat.mul_le_mul (hk.trans hm.le) hm.le
    have hwl' : W.length ≤ m ^ 4 + m := by
      have he : (m * m) ^ 2 = m ^ 4 := by ring
      rw [hwl, ← he]
      exact Nat.add_le_add (Nat.pow_le_pow_left hprod 2) (hgs.trans (Nat.le_succ _))
    exact ⟨_, hp, encodeCertificate_le hm hk ht hwl' hr⟩

private noncomputable def certificatePolynomial : Polynomial Nat :=
  let m := Polynomial.X + 1
  let w := m * (2 * m + 1)
  let t := m * (2 * w + 1)
  let s := m * (2 * t + 1)
  6 * w + 2 * s + (m ^ 4 + m) * (2 * t + 1) + 4

private theorem certificatePolynomial_eval (n : Nat) :
    certificatePolynomial.eval n = certificateBound (n + 1) := by
  simp [certificatePolynomial, certificateBound, tablesBound, traceBound, widthBound]

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) (delimit q.1 ++ q.2)).isSome &&
    checkCertificate.run (delimit q.1 ++ q.2)

private theorem verify_poly : IsPolyTime verify := by
  let parse : Bits → Bits := fun s => delimit (unframeBits (firstFrame s)) ++
    unframeBits (afterFrame s)
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hp : IsPolyTime parse := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  have hnat := polyDecodable_nat
  have hrow := polyDecodable_list hnat
  have htable := polyDecodable_list (polyDecodable_list hrow)
  have hw := polyDecodable_prod hrow (polyDecodable_prod hnat
    (polyDecodable_prod hrow (polyDecodable_prod htable (polyDecodable_list
      (polyDecodable_list hrow)))))
  have hi := polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list hrow) hnat)
  have hv := combine Bool.and ((polyDecodable_prod hi hw) parse hp)
    (hp.comp checkCertificate.poly)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hv
  rintro ⟨x, w⟩
  have he : parse (bitEncode (x, w)) = delimit x ++ w := by
    change parse (delimit (bitEncode x) ++ bitEncode w) = _
    simp [parse, unframeBits_encode]
  simp only [Function.comp_apply, he, verify]

private theorem verify_iff {x w : Bits} :
    verify (x, w) = true ↔
      ∃ i : PermutationGroupBaseInstance, ∃ c : Certificate,
        bitDecode x = some i ∧ bitDecode w = some c ∧ passes (i, c) := by
  have hd (i : PermutationGroupBaseInstance) (c : Certificate) :
      bitDecode (delimit x ++ w) = some (i, c) ↔ bitDecode x = some i ∧ bitDecode w = some c := by
    constructor
    · intro h
      simpa using decode_pair_fields h
    · rintro ⟨hi, hc⟩
      exact decodePack hi hc
  simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨i, c⟩, h⟩, hp⟩
    exact ⟨i, c, (hd i c).mp h |>.1, (hd i c).mp h |>.2,
      (checkCertificate.correct h).mp hp⟩
  · rintro ⟨i, c, hi, hc, hp⟩
    have h := (hd i c).mpr ⟨hi, hc⟩
    exact ⟨⟨(i, c), h⟩, (checkCertificate.correct h).mpr hp⟩

/-- **PERMUTATION GROUP BASE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem permutationGroupBase_mem_NP :
    permutationGroupBaseDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨certificatePolynomial, verify, verify_poly, fun x => ?_⟩
  cases h : bitDecode (α := PermutationGroupBaseInstance) x with
  | none => simp [permutationGroupBaseDec, h, verify_iff]
  | some i =>
    simp only [permutationGroupBaseDec, h, decide_eq_true_eq, certificatePolynomial_eval]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hp, hs⟩ := short_complete h hw hf
      exact ⟨bitEncode c, hs, verify_iff.mpr ⟨i, c, h, bitDecode_bitEncode c, hp⟩⟩
    · rintro ⟨w, _, hv⟩
      obtain ⟨j, c, hj, _, hp⟩ := verify_iff.mp hv
      have he : i = j := Option.some.inj (h.symm.trans hj)
      subst j
      exact accepts_sound i c hp

end MetaMathlibExt.Complexity.NPComplete.PermutationGroupBase
