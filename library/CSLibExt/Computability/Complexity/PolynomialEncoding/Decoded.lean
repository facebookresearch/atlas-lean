/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Polynomial-time checks on decoded data

Shared by the DEADLOCK POTENTIAL and KINGDOMINO verifiers. The readers, tests and size
bounds come from `CSLibExt.Complexity.NPComplete.DeadlockPotentialMemNP`. Tests work on
all successful decodings. Only the outer verifier needs to reject malformed encodings.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.Decoded

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete

local notation "Bits" => List Bool

/-! ### Polynomial-time operations on possibly noncanonical encodings -/

section

variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

/-- On each bit string decoding to an input, a polynomial-time map returns some bit string
decoding to the function value. -/
def Readable (f : Γ → α) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s x, bitDecode s = some x → bitDecode (F s) = some (f x)

/-- A polynomial-time Boolean test agrees with the predicate on every successful decode. -/
def Test (P : Γ → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ s x, bitDecode s = some x → (F s = true ↔ P x)

private theorem pack_decode {s t : Bits} {a : α} {b : β} (hs : bitDecode s = some a)
    (ht : bitDecode t = some b) : bitDecode (delimit s ++ t) = some (a, b) := by
  simp [Karp.ManipulationInstance.bitDecode_prod_eq, hs, ht]

theorem Readable.input : Readable (fun x : Γ => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

theorem Readable.const (a : α) : Readable (fun _ : Γ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

theorem Readable.fst {f : Γ → α × β} (hf : Readable f) : Readable fun x => (f x).1 := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨_, hF.comp polyFirstFrame, fun s x hs => (decode_pair_fields (h s x hs)).1⟩

theorem Readable.snd {f : Γ → α × β} (hf : Readable f) : Readable fun x => (f x).2 := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨_, hF.comp polyAfterFrame, fun s x hs => (decode_pair_fields (h s x hs)).2⟩

theorem Readable.lift {f : Γ → α} (hf : Readable f) :
    Readable fun x : Γ × β => f x.1 := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hF, fun s x hs => h _ _ (decode_pair_fields hs).1⟩

theorem Readable.get {f : Γ → List α} {j : Γ → ℕ} (hf : Readable f) (hj : Readable j)
    (d : α) : Readable fun x => (f x).getD (j x) d := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨J, hJ, hj⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hJ hF) (polyFrameAt hJ hF) (polyConst (bitEncode d)), ?_⟩
  intro s x hs
  have he : decodeNat (J s) = j x := Option.some.inj (hj s x hs)
  dsimp only
  rw [frameLt_decode (h s x hs), ← he]
  by_cases hj' : decodeNat (J s) < (f x).length
  · simp only [hj', decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hj']
    exact frameAt_decode (h s x hs) hj'
  · simp [hj']

-- The PARTITION reduction emits the sum as the target of its SUBSET-SUM instance.
theorem Readable.sum {f : Γ → List ℕ} (hf : Readable f) :
    Readable fun x => (f x).sum := by
  obtain ⟨F, hF, h⟩ := hf
  refine ⟨_, (hF.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, ?_⟩
  intro s x hs
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, h s x hs,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

theorem Readable.add {f g : Γ → ℕ} (hf : Readable f) (hg : Readable g) :
    Readable fun x => f x + g x := by
  obtain ⟨_, hF, h⟩ := hf
  obtain ⟨_, hG, k⟩ := hg
  refine ⟨_, polyEncodeAdd hF hG, fun s x hs => ?_⟩
  rw [Option.some.inj (h s x hs), Option.some.inj (k s x hs)]
  exact bitDecode_bitEncode _

theorem Readable.len {f : Γ → List α} (hf : Readable f) :
    Readable fun x => (f x).length := by
  obtain ⟨F, hF, h⟩ := hf
  have hp : Readable fun x => List.replicate (f x).length (1 : ℕ) := by
    have hm : IsPolyTime (marks (delimit (bitEncode (1 : ℕ)))) := polyBlocks _ _ _
    refine ⟨_, hF.comp hm, ?_⟩
    intro s x hs
    have hx := h s x hs
    change (undelimitBlocks (F s)).bind (List.mapM bitDecode) = some (f x) at hx
    obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp hx
    dsimp only
    rw [Function.comp_apply, blocks_decode_sound hb, marks_frames,
      length_eq_of_mapM_eq_some _ he]
    have he' : (List.replicate bs.length (delimit (bitEncode (1 : ℕ)))).flatten =
        bitEncode (List.replicate bs.length (1 : ℕ)) := by
      change _ = (((List.replicate bs.length (1 : ℕ)).map bitEncode).map delimit).flatten
      simp
    rw [he', bitDecode_bitEncode]
  simpa [List.sum_replicate] using hp.sum

variable {P Q : Γ → Prop} {f g : Γ → ℕ}

theorem Test.eq (hf : Readable f) (hg : Readable g) : Test fun x => f x = g x := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, k⟩ := hg
  refine ⟨_, polyNatEq hF hG, fun s x hs => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (F s) = f x from Option.some.inj (h s x hs),
    show decodeNat (G s) = g x from Option.some.inj (k s x hs)]

theorem Test.lt (hf : Readable f) (hg : Readable g) : Test fun x => f x < g x := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, k⟩ := hg
  refine ⟨_, polyNatLt hF hG, fun s x hs => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (F s) = f x from Option.some.inj (h s x hs),
    show decodeNat (G s) = g x from Option.some.inj (k s x hs)]

theorem Test.not (hp : Test P) : Test fun x => ¬ P x := by
  obtain ⟨F, hF, h⟩ := hp
  exact ⟨_, polyNotB hF, fun s x hs => by simp [← h s x hs]⟩

theorem Test.le (hf : Readable f) (hg : Readable g) : Test fun x => f x ≤ g x := by
  simpa only [not_lt] using (Test.lt hg hf).not

theorem Test.and (hp : Test P) (hq : Test Q) : Test fun x => P x ∧ Q x := by
  obtain ⟨F, hF, h⟩ := hp
  obtain ⟨G, hG, k⟩ := hq
  exact ⟨_, combine Bool.and hF hG, fun s x hs => by rw [Bool.and_eq_true, h s x hs, k s x hs]⟩

theorem Test.imp (hp : Test P) (hq : Test Q) : Test fun x => P x → Q x := by
  classical
  simpa only [not_and, not_not] using (hp.and hq.not).not

theorem Test.all {l : Γ → List α} {R : Γ → α → Prop} (hl : Readable l)
    (hr : Test fun x : Γ × α => R x.1 x.2) : Test fun x => ∀ a ∈ l x, R x a := by
  classical
  obtain ⟨L, hL, h⟩ := hl
  obtain ⟨F, hF, k⟩ := hr
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun c b => F (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hF) hi hL, ?_⟩
  intro s x hs
  rw [allF_decode (Q := fun a => decide (R x a)) (h s x hs) (fun b a hb => by
    rw [Bool.eq_iff_iff, k _ _ (pack_decode hs hb), decide_eq_true_eq])]
  simp

theorem Test.ex {l : Γ → List α} {R : Γ → α → Prop} (hl : Readable l)
    (hr : Test fun x : Γ × α => R x.1 x.2) : Test fun x => ∃ a ∈ l x, R x a := by
  classical
  simpa only [not_forall, not_not, exists_prop] using
    (Test.all (R := fun x a => ¬ R x a) hl hr.not).not

theorem Test.mem {l : Γ → List ℕ} (hf : Readable f) (hl : Readable l) :
    Test fun x => f x ∈ l x := by
  simpa only [exists_eq_right] using
    Test.ex (R := fun x a => a = f x) hl (Test.eq Readable.input.snd hf.lift)

end

/-- The list contains all indices through `n`, and `P` holds below `n`. -/
def Every (D : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ k ≤ n, k ∈ D) ∧ ∀ k < n, P k

theorem every_iff (D : List ℕ) (n : ℕ) (P : ℕ → Prop) :
    Every D n P ↔ 0 ∈ D ∧ ∀ k ∈ D, k < n → k + 1 ∈ D ∧ P k := by
  constructor
  · rintro ⟨hc, hp⟩
    exact ⟨hc 0 (by omega), fun k _ hk => ⟨hc _ hk, hp k hk⟩⟩
  · rintro ⟨hz, hs⟩
    have hc : ∀ k ≤ n, k ∈ D := by
      intro k hk
      induction k with
      | zero => exact hz
      | succ k ih => exact (hs k (ih (by omega)) hk).1
    exact ⟨hc, fun k hk => (hs k (hc k hk.le) hk).2⟩

variable {Γ : Type} [BitstringEncoding Γ] {d : Γ → List ℕ} {t : Γ → ℕ}

theorem Test.every {P : Γ → ℕ → Prop} (hd : Readable d) (ht : Readable t)
    (hp : Test fun x : Γ × ℕ => P x.1 x.2) : Test fun x => Every (d x) (t x) (P x) := by
  simp only [every_iff]
  have u : Readable (fun x : Γ × ℕ => x.2) := Readable.input.snd
  exact (Test.mem (.const 0) hd).and (Test.all hd ((Test.lt u ht.lift).imp
    ((Test.mem (u.add (.const 1)) hd.lift).and hp)))

theorem Test.or {P Q : Γ → Prop} (hp : Test P) (hq : Test Q) : Test fun x => P x ∨ Q x := by
  simpa only [not_not, or_iff_not_imp_left] using hp.not.imp hq

theorem Readable.pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : Γ → α} {b : Γ → β} (ha : Readable a) (hb : Readable b) : Readable fun x => (a x, b x) := by
  obtain ⟨_, h, e⟩ := ha
  obtain ⟨_, k, f⟩ := hb
  exact ⟨_, polyPack h k, fun _ _ hx => pack_decode (e _ _ hx) (f _ _ hx)⟩

/-! ### Certificate sizes -/

/-- The polynomial `n * (2 * a + 1)` in a semiring. For natural numbers this counts
bits in a framed list of `n` payloads of `a` bits each. -/
def listSize {R : Type} [Semiring R] (n a : R) := n * (2 * a + 1)

/-- The polynomial `2 * a + 1 + b` in a semiring. For natural numbers this counts
bits in a framed pair with payloads of `a` and `b` bits. -/
def pairSize {R : Type} [Semiring R] (a b : R) := 2 * a + 1 + b

theorem pair_bound {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {m n : ℕ} (ha : (bitEncode a).length ≤ m) (hb : (bitEncode b).length ≤ n) :
    (bitEncode (a, b)).length ≤ pairSize m n := by
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
  rw [List.length_append, length_delimit, pairSize]
  omega

theorem list_bound {α : Type} [BitstringEncoding α] {m a : ℕ} {l : List α}
    (hl : l.length ≤ m) (hf : ∀ y ∈ l, (bitEncode y).length ≤ a) :
    (bitEncode l).length ≤ listSize m a := by
  have aux : ∀ l : List α, (∀ y ∈ l, (bitEncode y).length ≤ a) →
      (bitEncode l).length ≤ l.length * (2 * a + 1) := by
    intro l hl
    induction l with
    | nil => rw [List.length_nil, Nat.zero_mul]; exact le_refl 0
    | cons y ys ih =>
      have hh := hl y (by simp)
      have ht := ih fun z hz => hl z (by simp [hz])
      change (delimit (bitEncode y) ++ bitEncode ys).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
      omega
  exact (aux l hf).trans (Nat.mul_le_mul_right _ hl)

/-! ### Checking an instance-certificate pair, including decodability -/

theorem Test.verifier {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {R : α → β → Prop} (hR : Test fun q : α × β => R q.1 q.2)
    (hi : PolyDecodable α) (hc : PolyDecodable β) :
    ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
      V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ R i c := by
  obtain ⟨F, hF, h⟩ := hR
  have hb : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hb
  have hW := polyAfterFrame.comp hb
  let V : Bits × Bits → Bool := fun q => (bitDecode (α := α) q.1).isSome &&
    (bitDecode (α := β) q.2).isSome && F (delimit q.1 ++ q.2)
  refine ⟨V, ?_, fun x w => ?_⟩
  · refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hX) (hc _ hW))
      ((polyPack hX hW).comp hF)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · cases hx : bitDecode (α := α) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := β) w with
      | none => simp [V, hx, hw]
      | some c => simp [V, hx, hw, h _ _ (pack_decode hx hw)]

end Cslib.Complexity.PolynomialEncoding.Decoded
