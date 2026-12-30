/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticCongruencesFactoredDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.QuadraticCongruencesMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases

/-!
# QUADRATIC CONGRUENCES with a factored modulus belongs to NP

The verifier checks the underlying congruence, the prime factorization and the local roots.
For each prime power `m`, it checks that the list has no duplicates, that every entry is a
root below `m`, and that some listed `x` and `z` (not necessarily distinct) satisfy
`x + z ≡ 0 [MOD m]`. For each listed root `u` and each step `d` in the certificate, it
also checks that if `u + d` is a root modulo `m`, then `(u + d) % m` is listed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticCongruencesFactored

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MinimumEquivalentDigraph (length_encode_list_le)
open Polynomial (X C)

/-! ### Composing certificates on decoded values

A `Read` need only produce *some* encoding of the result. Both time and certificate length
are measured against the actual input, not its re-encoding. The raw machines run on all
strings; the outer verifier rejects decoding failures before using their specifications.

`Test` is a deterministic test. `Cert` pairs such a test with a decodable witness type.
Soundness holds for *all* decoded witnesses; completeness requires one short witness.
This distinction lets a single polynomial bound the whole certificate without testing
separate size bounds at each nested guess. `Small` tracks numerical bounds, so for a
binary field it applies to the bit length, not in general to the value.
-/

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

-- The two inductive judgments specify the finite grammar of the verifier. In particular,
-- there is no general exponentiation primitive or quantifier up to a binary number.
private inductive Read : {A B : Type} → [BitstringEncoding A] → [BitstringEncoding B] →
    (A → B) → Prop
  | input {A : Type} [BitstringEncoding A] : Read fun a : A => a
  | const {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (b : B) : Read fun _ : A => b
  | fst {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]
      {f : A → B × D} (h : Read f) : Read fun a => (f a).1
  | snd {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]
      {f : A → B × D} (h : Read f) : Read fun a => (f a).2
  | pair {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]
      {f : A → B} {g : A → D} (hf : Read f) (hg : Read g) : Read fun a => (f a, g a)
  | comp {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]
      {f : A → B} {g : B → D} (hg : Read g) (hf : Read f) : Read fun a => g (f a)
  | add {A : Type} [BitstringEncoding A] {x y : A → ℕ} (hx : Read x) (hy : Read y) :
      Read fun a => x a + y a
  | mul {A : Type} [BitstringEncoding A] {x y : A → ℕ} (hx : Read x) (hy : Read y) :
      Read fun a => x a * y a
  | get {A B : Type} [BitstringEncoding A] [BitstringEncoding B] [Inhabited B]
      {l : A → List B} {x : A → ℕ} (hl : Read l) (hx : Read x) :
      Read fun a => (l a)[x a]?.getD default

private inductive Test : {A : Type} → [BitstringEncoding A] → (A → Prop) → Prop
  | eq {A : Type} [BitstringEncoding A] {x y : A → ℕ} (hx : Read x) (hy : Read y) :
      Test fun a => x a = y a
  | lt {A : Type} [BitstringEncoding A] {x y : A → ℕ} (hx : Read x) (hy : Read y) :
      Test fun a => x a < y a
  | lenEq {A B : Type} [BitstringEncoding A] [BitstringEncoding B] {l : A → List B}
      {x : A → ℕ} (hl : Read l) (hx : Read x) : Test fun a => (l a).length = x a
  | nodup {A : Type} [BitstringEncoding A] {l : A → List ℕ} (hl : Read l) :
      Test fun a => (l a).Nodup
  | comp {A B : Type} [BitstringEncoding A] [BitstringEncoding B] {f : A → B} {P : B → Prop}
      (hp : Test P) (hf : Read f) : Test fun a => P (f a)
  | neg {A : Type} [BitstringEncoding A] {P : A → Prop} (hp : Test P) : Test fun a => ¬P a
  | and {A : Type} [BitstringEncoding A] {P Q : A → Prop} (hp : Test P) (hq : Test Q) :
      Test fun a => P a ∧ Q a
  | or {A : Type} [BitstringEncoding A] {P Q : A → Prop} (hp : Test P) (hq : Test Q) :
      Test fun a => P a ∨ Q a
  | any {A B : Type} [BitstringEncoding A] [BitstringEncoding B] {l : A → List B}
      (hl : Read l) {P : A → B → Prop} (hp : Test fun t : A × B => P t.1 t.2) :
      Test fun a => ∃ b ∈ l a, P a b

namespace Read
export Test (eq lt lenEq nodup)
end Read

private theorem Read.compile {f : A → B} (hf : Read f) :
    ∃ r : Bits → Bits, IsPolyTime r ∧
      ∀ s a, bitDecode s = some a → bitDecode (r s) = some (f a) := by
  induction hf with
  | input => exact ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ _ h => h⟩
  | const b => exact ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode _⟩
  | fst _ ih =>
    obtain ⟨_, hr, h⟩ := ih
    exact ⟨_, hr.comp polyFirstFrame, fun s a ha => (decode_pair_fields (h s a ha)).1⟩
  | snd _ ih =>
    obtain ⟨_, hr, h⟩ := ih
    exact ⟨_, hr.comp polyAfterFrame, fun s a ha => (decode_pair_fields (h s a ha)).2⟩
  | pair _ _ ih jk =>
    obtain ⟨_, hr, h⟩ := ih
    obtain ⟨_, ht, k⟩ := jk
    exact ⟨_, polyPack hr ht, fun s a ha => by simp [KAnonymity.bitDecode_pair, h s a ha, k s a ha]⟩
  | comp _ _ ih jk =>
    obtain ⟨_, ht, k⟩ := ih
    obtain ⟨_, hr, h⟩ := jk
    exact ⟨_, hr.comp ht, fun s a ha => k _ _ (h s a ha)⟩
  | add _ _ ih jk =>
    obtain ⟨_, hr, h⟩ := ih
    obtain ⟨_, ht, k⟩ := jk
    refine ⟨_, polyEncodeAdd hr ht, fun s a ha => ?_⟩
    exact congrArg some ((decode_encodeNat _).trans
      (congrArg₂ Nat.add (Option.some.inj (h s a ha)) (Option.some.inj (k s a ha))))
  | mul _ _ ih jk =>
    obtain ⟨_, hr, h⟩ := ih
    obtain ⟨_, ht, k⟩ := jk
    refine ⟨_, polyEncodeMul hr ht, fun s a ha => ?_⟩
    exact congrArg some ((decode_encodeNat _).trans
      (congrArg₂ Nat.mul (Option.some.inj (h s a ha)) (Option.some.inj (k s a ha))))
  | @get A B _ _ _ l x _ _ ih jk =>
    obtain ⟨r, hr, h⟩ := ih
    obtain ⟨t, ht, k⟩ := jk
    refine ⟨_, polyIte (polyFrameLt ht hr) (polyFrameAt ht hr)
      (polyConst (bitEncode (default : B))), fun s a ha => ?_⟩
    simp only [frameLt_decode (h s a ha) (t s), decide_eq_true_eq,
      ← show decodeNat (t s) = x a from Option.some.inj (k s a ha)]
    split
    · next hi => rw [List.getElem?_eq_getElem hi]; exact frameAt_decode (h s a ha) hi
    · next hi => simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem Test.compile {P : A → Prop} (hp : Test P) :
    ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → (r s ↔ P a) := by
  classical
  induction hp with
  | eq hx hy =>
    obtain ⟨_, hr, h⟩ := hx.compile
    obtain ⟨_, ht, k⟩ := hy.compile
    refine ⟨_, polyNatEq hr ht, fun s a ha => ?_⟩
    rw [decide_eq_true_eq]
    exact Iff.of_eq (congrArg₂ (@Eq ℕ) (Option.some.inj (h s a ha)) (Option.some.inj (k s a ha)))
  | lt hx hy =>
    obtain ⟨_, hr, h⟩ := hx.compile
    obtain ⟨_, ht, k⟩ := hy.compile
    refine ⟨_, polyNatLt hr ht, fun s a ha => ?_⟩
    rw [decide_eq_true_eq]
    exact Iff.of_eq (congrArg₂ Nat.lt (Option.some.inj (h s a ha)) (Option.some.inj (k s a ha)))
  | lenEq hl hx =>
    obtain ⟨_, hr, h⟩ := hl.compile
    obtain ⟨_, ht, k⟩ := hx.compile
    refine ⟨_, polyFrameCountEq ht hr, fun s a ha => ?_⟩
    rw [frameCountEq_decode (h s a ha), decide_eq_true_eq]
    exact Iff.of_eq (congrArg₂ (@Eq ℕ) rfl (Option.some.inj (k s a ha)))
  | nodup hl =>
    obtain ⟨_, hr, h⟩ := hl.compile
    exact ⟨_, BanksWinner.polyNodupNat hr, fun s a ha => by simp [h s a ha]⟩
  | comp _ hf ih =>
    obtain ⟨_, hr, h⟩ := hf.compile
    obtain ⟨_, ht, k⟩ := ih
    exact ⟨_, hr.comp ht, fun s a ha => k _ _ (h s a ha)⟩
  | neg _ ih =>
    obtain ⟨_, hr, h⟩ := ih
    exact ⟨_, polyNotB hr, fun s a ha => by simp [← h s a ha]⟩
  | and _ _ ih jk =>
    obtain ⟨_, hr, h⟩ := ih
    obtain ⟨_, ht, k⟩ := jk
    exact ⟨_, combine Bool.and hr ht, fun s a ha => by rw [Bool.and_eq_true, h s a ha, k s a ha]⟩
  | or _ _ ih jk =>
    obtain ⟨_, hr, h⟩ := ih
    obtain ⟨_, ht, k⟩ := jk
    exact ⟨_, combine Bool.or hr ht, fun s a ha => by rw [Bool.or_eq_true, h s a ha, k s a ha]⟩
  | @any A B _ _ l hl P _ ih =>
    obtain ⟨r, hr, h⟩ := hl.compile
    obtain ⟨t, ht, k⟩ := ih
    have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
    refine ⟨_, polyAnyF (P := fun c b => t (delimit c ++ b))
      ((polyPack polyFirstFrame polyAfterFrame).comp ht) hi hr, fun s a ha => ?_⟩
    rw [anyF_decode (Q := fun b => decide (P a b)) (h s a ha) (by
      intro u b hu
      have hd : bitDecode (delimit s ++ u) = some (a, b) := by
        simp [KAnonymity.bitDecode_pair, ha, hu]
      exact Bool.eq_iff_iff.mpr ((k _ _ hd).trans decide_eq_true_iff.symm))]
    simp

private def Small (f : A → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ s a, bitDecode s = some a → f a ≤ p.eval s.length

private def Cert (P : A → Prop) : Prop :=
  ∃ (W : Type) (_ : BitstringEncoding W) (_ : Inhabited W) (R : A × W → Prop),
    PolyDecodable W ∧ Test R ∧ (∀ a w, R (a, w) → P a) ∧
    ∃ p : Polynomial ℕ, ∀ s a, bitDecode s = some a → P a →
      ∃ w, (bitEncode w).length ≤ p.eval s.length ∧ R (a, w)

private theorem Read.up {f : A → B} (h : Read f) : Read fun a : A × D => f a.1 :=
  h.comp Read.input.fst

private theorem Test.all {l : A → List B} (hl : Read l) {P : A → B → Prop}
    (hp : Test fun t : A × B => P t.1 t.2) : Test fun a => ∀ b ∈ l a, P a b := by
  simpa using (Test.any hl (P := fun a b => ¬P a b) hp.neg).neg

private theorem Small.const (k : ℕ) : Small (fun _ : A => k) :=
  ⟨C k, fun _ _ _ => by simp⟩

private theorem Small.add {f g : A → ℕ} (hf : Small f) (hg : Small g) :
    Small fun a => f a + g a := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨p + q, fun s a h => ?_⟩
  rw [Polynomial.eval_add]
  exact Nat.add_le_add (hp s a h) (hq s a h)

private theorem Small.mul {f g : A → ℕ} (hf : Small f) (hg : Small g) :
    Small fun a => f a * g a := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨p * q, fun s a h => ?_⟩
  rw [Polynomial.eval_mul]
  exact Nat.mul_le_mul (hp s a h) (hq s a h)

private theorem Read.size {f : A → ℕ} (hf : Read f) : Small fun a => (f a).size := by
  obtain ⟨r, hr, h⟩ := hf.compile
  obtain ⟨p, hp⟩ := hr.length_bound
  refine ⟨p + 1, fun s a ha => ?_⟩
  have hn := MinimumEquivalentDigraph.size_decodeNat_le (r s)
  rw [show decodeNat (r s) = f a from Option.some.inj (h s a ha)] at hn
  simpa using hn.trans (Nat.add_le_add_right (hp s) 1)

private theorem Read.length {l : A → List B} (hl : Read l) : Small fun a => (l a).length := by
  obtain ⟨r, hr, h⟩ := hl.compile
  obtain ⟨p, hp⟩ := hr.length_bound
  exact ⟨p, fun s a ha => (decoded_list_length_le (h s a ha)).trans (hp s)⟩

private theorem Test.cert {P : A → Prop} (hp : Test P) : Cert P := by
  refine ⟨ℕ, inferInstance, inferInstance, _, polyDecodable_nat, hp.comp Read.input.fst,
    fun _ _ h => h, 0, fun _ _ _ h => ⟨0, ?_, h⟩⟩
  simp

private theorem Cert.comp {P : B → Prop} (h : Cert P) {f : A → B} (hf : Read f) :
    Cert fun a => P (f a) := by
  obtain ⟨W, _, _, R, hd, ht, hs, p, hp⟩ := h
  refine ⟨W, inferInstance, inferInstance, _, hd, ht.comp (hf.up.pair Read.input.snd),
    fun a w => hs (f a) w, ?_⟩
  obtain ⟨r, hr, h⟩ := hf.compile
  obtain ⟨q, hq⟩ := hr.length_bound
  refine ⟨p.comp q, fun s a ha hP => ?_⟩
  obtain ⟨w, hw, he⟩ := hp _ _ (h s a ha) hP
  exact ⟨w, by rw [Polynomial.eval_comp]; exact hw.trans (TM2Composition.eval_mono p (hq s)), he⟩

private theorem Cert.iff {P Q : A → Prop} (hp : Cert P) (h : ∀ a, P a ↔ Q a) : Cert Q :=
  (show P = Q from funext fun a => propext (h a)) ▸ hp

private theorem Cert.and {P Q : A → Prop} (hp : Cert P) (hq : Cert Q) :
    Cert fun a => P a ∧ Q a := by
  obtain ⟨U, _, _, R, hd, ht, hs, p, hp⟩ := hp
  obtain ⟨V, _, _, S, he, hu, hk, q, hq⟩ := hq
  have hr := ht.comp (A := A × U × V) (Read.input.fst.pair Read.input.snd.fst)
  have hv := hu.comp (A := A × U × V) (Read.input.fst.pair Read.input.snd.snd)
  refine ⟨U × V, inferInstance, inferInstance, fun z => R (z.1, z.2.1) ∧ S (z.1, z.2.2),
    polyDecodable_prod hd he, hr.and hv,
    fun a w h => ⟨hs a _ h.1, hk a _ h.2⟩, 2 * p + 1 + q, fun s a ha h => ?_⟩
  obtain ⟨u, hul, hur⟩ := hp _ _ ha h.1
  obtain ⟨v, hvl, hvr⟩ := hq _ _ ha h.2
  refine ⟨(u, v), ?_, hur, hvr⟩
  change (delimit (bitEncode u) ++ bitEncode v).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat]
  omega

private theorem Cert.or {P Q : A → Prop} (hp : Cert P) (hq : Cert Q) :
    Cert fun a => P a ∨ Q a := by
  obtain ⟨U, _, _, R, hd, ht, hs, p, hp⟩ := hp
  obtain ⟨V, _, _, S, he, hu, hk, q, hq⟩ := hq
  have hr := ht.comp (A := A × U × V) (Read.input.fst.pair Read.input.snd.fst)
  have hv := hu.comp (A := A × U × V) (Read.input.fst.pair Read.input.snd.snd)
  refine ⟨U × V, inferInstance, inferInstance, fun z => R (z.1, z.2.1) ∨ S (z.1, z.2.2),
    polyDecodable_prod hd he, hr.or hv,
    fun a w h => h.imp (hs a _) (hk a _),
    2 * (p + C (bitEncode (default : U)).length) + 1 + q + C (bitEncode (default : V)).length,
    fun s a ha h => ?_⟩
  rcases h with h | h
  · obtain ⟨u, hul, hur⟩ := hp _ _ ha h
    refine ⟨(u, default), ?_, Or.inl hur⟩
    change (delimit (bitEncode u) ++ bitEncode (default : V)).length ≤ _
    simp [length_delimit]; omega
  · obtain ⟨v, hvl, hvr⟩ := hq _ _ ha h
    refine ⟨(default, v), ?_, Or.inr hvr⟩
    change (delimit (bitEncode (default : U)) ++ bitEncode v).length ≤ _
    simp [length_delimit]; omega

-- Guess an auxiliary value and certify the relation it must satisfy. Only completeness
-- needs a size estimate: soundness is unconditional on the length of a purported witness.
private theorem Cert.via [Inhabited B] {P : A → Prop} {f : A → ℕ} (hf : Small f)
    (hd : PolyDecodable B) {R : A → B → Prop} (hr : Cert fun z : A × B => R z.1 z.2)
    (sound : ∀ a b, R a b → P a)
    (complete : ∀ a, P a → ∃ b, (bitEncode b).length ≤ f a ∧ R a b) : Cert P := by
  obtain ⟨W, _, _, S, he, ht, hs, p, hp⟩ := hr
  obtain ⟨q, hq⟩ := hf
  refine ⟨B × W, inferInstance, inferInstance, _, polyDecodable_prod hd he,
    ht.comp ((Read.input.fst.pair Read.input.snd.fst).pair Read.input.snd.snd),
    fun a w h => sound a w.1 (hs _ _ h), 2 * q + 1 + p.comp (2 * X + 1 + q),
    fun s a ha h => ?_⟩
  obtain ⟨b, hb, hR⟩ := complete a h
  have hl := hb.trans (hq s a ha)
  obtain ⟨w, hw, hw'⟩ := hp (delimit s ++ bitEncode b) (a, b)
    (by simp [KAnonymity.bitDecode_pair, ha]) hR
  refine ⟨(b, w), ?_, hw'⟩
  have hm : (delimit s ++ bitEncode b).length ≤ (2 * X + 1 + q).eval s.length := by
    simp [length_delimit]; omega
  have := hw.trans (TM2Composition.eval_mono p hm)
  change (delimit (bitEncode b) ++ bitEncode w).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_comp] at this ⊢
  omega

private theorem entryLength {s : Bits} {l : List B} (h : bitDecode s = some l)
    {b : B} (hb : b ∈ l) : ∃ t : Bits, t.length ≤ s.length ∧ bitDecode t = some b := by
  classical
  have existsLength (x : B) : ∃ n, ∃ t : Bits, t.length = n ∧ bitDecode t = some x :=
    ⟨_, _, rfl, bitDecode_bitEncode x⟩
  let size (x : B) := Nat.find (existsLength x)
  have hsum := sum_le_of_decode size (fun t x ht => Nat.find_min' (existsLength x) ⟨t, rfl, ht⟩) h
  obtain ⟨t, ht, htb⟩ := Nat.find_spec (existsLength b)
  have hle := List.single_le_sum (l := l.map size) (fun _ _ => Nat.zero_le _) (size b)
    (List.mem_map_of_mem hb)
  exact ⟨t, ht.le.trans (hle.trans hsum), htb⟩

private theorem Cert.any {l : A → List B} (hl : Read l) {P : A → B → Prop}
    (h : Cert fun t : A × B => P t.1 t.2) : Cert fun a => ∃ b ∈ l a, P a b := by
  obtain ⟨W, _, _, R, hd, ht, hs, p, hp⟩ := h
  refine ⟨W, inferInstance, inferInstance, fun z => ∃ b ∈ l z.1, R ((z.1, b), z.2), hd,
    Test.any hl.up (P := fun z b => R ((z.1, b), z.2))
      (ht.comp ((Read.input.fst.fst.pair Read.input.snd).pair Read.input.fst.snd)), ?_, ?_⟩
  · rintro a w ⟨b, hb, hr⟩
    exact ⟨b, hb, hs _ _ hr⟩
  obtain ⟨r, hr, h⟩ := hl.compile
  obtain ⟨q, hq⟩ := hr.length_bound
  refine ⟨p.comp (2 * X + 1 + q), ?_⟩
  rintro s a ha ⟨b, hb, hP⟩
  obtain ⟨t, ht, ht'⟩ := entryLength (h s a ha) hb
  obtain ⟨w, hw, hR⟩ := hp (delimit s ++ t) (a, b) (by simp [KAnonymity.bitDecode_pair, ha, ht']) hP
  refine ⟨w, ?_, b, hb, hR⟩
  rw [Polynomial.eval_comp]
  exact hw.trans (TM2Composition.eval_mono _ (by simpa [length_delimit] using ht.trans (hq s)))

-- Supply a list of witnesses and search it for each entry. Its length need not be checked:
-- for completeness, one short witness per entry is enough, even with repeated entries.
private theorem Cert.all {l : A → List B} (hl : Read l) {P : A → B → Prop}
    (h : Cert fun t : A × B => P t.1 t.2) : Cert fun a => ∀ b ∈ l a, P a b := by
  obtain ⟨W, _, _, R, hd, ht, hs, p, hp⟩ := h
  refine ⟨List W, inferInstance, inferInstance, fun z => ∀ b ∈ l z.1, ∃ w ∈ z.2, R ((z.1, b), w),
    polyDecodable_list hd,
    Test.all hl.up (P := fun z b => ∃ w ∈ z.2, R ((z.1, b), w))
      (Test.any Read.input.fst.snd (P := fun z w => R ((z.1.1, z.2), w))
        (ht.comp ((Read.input.fst.fst.fst.pair Read.input.fst.snd).pair Read.input.snd))), ?_, ?_⟩
  · intro a ws h b hb
    obtain ⟨w, -, hw⟩ := h b hb
    exact hs _ _ hw
  obtain ⟨r, hr, h⟩ := hl.compile
  obtain ⟨q, hq⟩ := hr.length_bound
  let u := p.comp (2 * X + 1 + q)
  refine ⟨q * (2 * u + 1), fun s a ha hP => ?_⟩
  have get (b) (hb : b ∈ l a) : ∃ w, (bitEncode w).length ≤ u.eval s.length ∧ R ((a, b), w) := by
    obtain ⟨t, ht, ht'⟩ := entryLength (h s a ha) hb
    obtain ⟨w, hw, hR⟩ := hp (delimit s ++ t) (a, b)
      (by simp [KAnonymity.bitDecode_pair, ha, ht']) (hP b hb)
    refine ⟨w, ?_, hR⟩
    rw [Polynomial.eval_comp]
    exact hw.trans (TM2Composition.eval_mono _ (by simpa [length_delimit] using ht.trans (hq s)))
  choose! w hw hw' using get
  refine ⟨(l a).map w, ?_, fun b hb => ⟨w b, List.mem_map_of_mem hb, hw' b hb⟩⟩
  apply (length_encode_list_le _ (u.eval s.length) (by
    rintro _ hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact hw b hb)).trans
  rw [List.length_map, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  exact Nat.mul_le_mul_right _ ((decoded_list_length_le (h s a ha)).trans (hq s))

/-! ### Binary arithmetic and list access -/

variable {x y m : A → ℕ}

private theorem Read.le (hx : Read x) (hy : Read y) : Test fun a => x a ≤ y a := by
  simpa using (hy.lt hx).neg

private theorem Read.mem (hx : Read x) {l : A → List ℕ} (hl : Read l) :
    Test fun a => x a ∈ l a := by
  simpa using Test.any hl (P := fun a b => b = x a) (Read.input.snd.eq hx.up)

private theorem Cert.bounded (hx : Read x) {P : A → ℕ → Prop}
    (h : Cert fun z : A × ℕ => P z.1 z.2) : Cert fun a => ∃ i ≤ x a, P a i := by
  refine Cert.via hx.size polyDecodable_nat (R := fun a i => i ≤ x a ∧ P a i)
    ((Read.input.snd.le hx.up).cert.and h) (fun _ i hh => ⟨i, hh⟩) ?_
  rintro a ⟨i, hi, hp⟩
  exact ⟨i, by rw [BinaryNatEncoding.length_bitEncode]; exact Nat.size_le_size hi, hi, hp⟩

private theorem Cert.rem (hx : Read x) (hm : Read m) (hy : Read y) :
    Cert fun a => x a % m a = y a := by
  refine (Cert.bounded hx (P := fun a q => m a * q + y a = x a ∧ (m a = 0 ∨ y a < m a))
    ((((hm.up.mul Read.input.snd).add hy.up).eq hx.up).cert.and
      ((hm.up.eq (.const 0)).cert.or (hy.up.lt hm.up).cert))).iff ?_
  intro a
  constructor
  · rintro ⟨q, -, h, hz | hl⟩
    · simpa [hz] using h.symm
    · rw [← h, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  · intro h
    rw [← h]
    exact ⟨_, Nat.div_le_self _ _, Nat.div_add_mod _ _,
      (Nat.eq_zero_or_pos (m a)).imp_right (Nat.mod_lt _)⟩

private theorem Cert.cong (hx : Read x) (hy : Read y) (hm : Read m) :
    Cert fun a => x a ≡ y a [MOD m a] := by
  refine (Cert.bounded hx (P := fun a r => x a % m a = r ∧ y a % m a = r)
    ((Cert.rem hx.up hm.up Read.input.snd).and (Cert.rem hy.up hm.up Read.input.snd))).iff ?_
  exact fun _ => ⟨fun ⟨_, _, h, k⟩ => h.trans k.symm, fun h => ⟨_, Nat.mod_le _ _, rfl, h.symm⟩⟩

-- The list of indices is itself certified: it contains zero and is closed under successor
-- up to the length. This includes the final index, for the endpoint of a running product.
private theorem Cert.indices {l : A → List B} (hl : Read l) {P : A → ℕ → Prop}
    (h : Cert fun z : A × ℕ => P z.1 z.2) : Cert fun a => ∀ i ≤ (l a).length, P a i := by
  have hn := hl.length.add (.const 1)
  refine Cert.via (hn.mul (((Small.const 2).mul hn).add (.const 1)))
    (polyDecodable_list polyDecodable_nat)
    (R := fun a t => 0 ∈ t ∧ ∀ i ∈ t, P a i ∧ ((l a).length = i ∨ i + 1 ∈ t))
    (((Read.const 0).mem Read.input.snd).cert.and (Cert.all Read.input.snd
      (P := fun z i => P z.1 i ∧ ((l z.1).length = i ∨ i + 1 ∈ z.2))
      ((h.comp (Read.input.fst.fst.pair Read.input.snd)).and
        ((hl.up.up.lenEq Read.input.snd).cert.or
          (((Read.input.snd.add (.const 1)).mem Read.input.fst.snd).cert))))) ?_ ?_
  · rintro a t ⟨hz, ht⟩ i hi
    apply (ht i _).1
    induction i with
    | zero => exact hz
    | succ i ih => exact (ht i (ih (by omega))).2.resolve_left (by omega)
  · intro a hp
    refine ⟨List.range ((l a).length + 1), bounded_nat_list_encode_length_le _ _ (by simp)
      (fun _ => List.mem_range.mp), by simp, fun i hi => ?_⟩
    rw [List.mem_range] at hi
    exact ⟨hp i (by omega), by rw [List.mem_range]; omega⟩

private theorem Cert.before {l : A → List B} (hl : Read l) {P : A → ℕ → Prop}
    (h : Cert fun z : A × ℕ => P z.1 z.2) : Cert fun a => ∀ i < (l a).length, P a i := by
  refine (Cert.indices hl (P := fun a i => (l a).length = i ∨ P a i)
    ((hl.up.lenEq Read.input.snd).cert.or h)).iff ?_
  exact fun _ => ⟨fun k i hi => (k i hi.le).resolve_left (by omega),
    fun k i hi => (lt_or_eq_of_le hi).elim (fun h => Or.inr (k i h)) (fun h => Or.inl h.symm)⟩

/-! ### Products and powers -/

private theorem Cert.product [Inhabited B] {l : A → List B} (hl : Read l) (hx : Read x)
    (v : B → ℕ) (hv : Cert fun z : B × ℕ => v z.1 = z.2) :
    Cert fun a => 0 < x a ∧ (List.map v (l a)).prod = x a := by
  let step (a : A) (t : List ℕ) (i : ℕ) :=
    ((l a).length = i ∧ t[i]?.getD default = 1) ∨
    ((l a).length ≠ i ∧ ∃ y ≤ x a, v ((l a)[i]?.getD default) = y ∧
      t[i]?.getD default = y * (t[i + 1]?.getD default))
  have check : Cert fun z : (A × List ℕ) × ℕ => step z.1.1 z.1.2 z.2 := by
    have hi : Read (fun z : (A × List ℕ) × ℕ => z.2) := Read.input.snd
    have ht : Read (fun z : (A × List ℕ) × ℕ => z.1.2) := Read.input.fst.snd
    have hd := hl.up.up.lenEq hi
    have he := ht.get hi
    have hn := ht.get (hi.add (.const 1))
    exact (hd.cert.and (he.eq (.const 1)).cert).or (hd.neg.cert.and (Cert.bounded hx.up.up
      (P := fun z y => v ((l z.1.1)[z.2]?.getD default) = y ∧
        z.1.2[z.2]?.getD default = y * (z.1.2[z.2 + 1]?.getD default))
      ((hv.comp ((hl.up.up.get hi).up.pair Read.input.snd)).and
        (he.up.eq (Read.input.snd.mul hn.up)).cert)))
  refine Cert.via ((hl.length.add (.const 1)).mul (((Small.const 2).mul hx.size).add (.const 1)))
    (polyDecodable_list polyDecodable_nat)
    (R := fun a t => 0 < x a ∧ t[0]?.getD default = x a ∧ ∀ i ≤ (l a).length, step a t i)
    (((Read.const 0).lt hx.up).cert.and (((Read.input.snd.get (.const 0)).eq hx.up).cert.and
      (Cert.indices hl.up (P := fun z i => step z.1 z.2 i) check))) ?_ ?_
  · rintro a t ⟨hpos, hzero, hs⟩
    have aux (i : ℕ) (hi : i ≤ (l a).length) :
        ((l a).drop i |>.map v).prod = t[i]?.getD default := by
      induction hi using Nat.decreasingInduction with
      | self =>
        have ht := ((hs _ le_rfl).resolve_right (fun h => h.1 rfl)).2
        rw [List.drop_length, List.map_nil, List.prod_nil, ht]
      | of_succ i hi ih =>
        obtain ⟨-, y, -, hy, he⟩ := (hs i hi.le).resolve_left (fun h => hi.ne' h.1)
        rw [← List.getElem_cons_drop hi, List.map_cons, List.prod_cons, ih, he]
        rw [List.getElem?_eq_getElem hi, Option.getD_some] at hy
        rw [hy]
    exact ⟨hpos, by simpa only [List.drop_zero] using (aux 0 (Nat.zero_le _)).trans hzero⟩
  · rintro a ⟨hpos, hprod⟩
    let f (i : ℕ) := ((l a).drop i |>.map v).prod
    let t := (List.range ((l a).length + 1)).map f
    have bound (i : ℕ) : f i ≤ x a := by
      apply Nat.le_of_dvd hpos
      refine ⟨((l a).map v |>.take i).prod, ?_⟩
      rw [← hprod, mul_comm, ← List.prod_take_mul_prod_drop ((l a).map v) i]
      simp [f]
    have get (i : ℕ) (hi : i ≤ (l a).length) : t[i]?.getD default = f i := by
      rw [List.getElem?_eq_getElem (show i < t.length by simpa [t] using hi)]
      simp [t]
    refine ⟨t, ?_, hpos, by rw [get 0 (Nat.zero_le _)]; simpa [f] using hprod, ?_⟩
    · apply (list_nat_encode_length_le t (x a).size ?_).trans
      · simp [t]
      · intro y hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
        exact Nat.size_le_size (bound i)
    · intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · exact Or.inl ⟨rfl, by rw [get _ le_rfl]; unfold f; rw [List.drop_length]; rfl⟩
      have hs : f i = v (l a)[i] * f (i + 1) := by
        unfold f
        rw [← List.getElem_cons_drop hi, List.map_cons, List.prod_cons]
      refine Or.inr ⟨hi.ne', v (l a)[i], Nat.le_of_dvd hpos ?_,
        by rw [List.getElem?_eq_getElem hi]; rfl, by rw [get _ hi.le, get _ hi, hs]⟩
      rw [← hprod]
      exact List.dvd_prod (List.mem_map_of_mem (List.getElem_mem hi))

private theorem halves (n : ℕ) : ∃ l : List ℕ, n ∈ l ∧ l.length ≤ n.size + 1 ∧
    ∀ i ∈ l, i ≤ n ∧ i / 2 ∈ l := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n; exact ⟨[0], by simp⟩
    have h := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide : 1 < 2)
    obtain ⟨l, hl, hlen, hc⟩ := ih _ h
    refine ⟨n :: l, by simp, ?_, ?_⟩
    · have hsize : (n / 2).size < n.size := by
        have := Nat.size_pos.mpr (Nat.pos_of_ne_zero hz)
        suffices (n / 2).size ≤ n.size - 1 by omega
        rw [Nat.size_le]
        have hn := Nat.lt_size_self n
        rw [show n.size = n.size - 1 + 1 by omega, pow_succ] at hn
        omega
      simp only [List.length_cons]; omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨le_rfl, List.mem_cons_of_mem _ hl⟩
      · exact ⟨(hc i hi).1.trans h.le, List.mem_cons_of_mem _ (hc i hi).2⟩

private def powerStep (b m : ℕ) (t : List (ℕ × ℕ)) (u : ℕ × ℕ) : Prop :=
  (u.1 = 0 ∧ 1 % m = u.2) ∨ ∃ v ∈ t, v.1 < u.1 ∧
    ((v.1 + v.1 = u.1 ∧ v.2 * v.2 % m = u.2) ∨
      (v.1 + v.1 + 1 = u.1 ∧ v.2 * v.2 * b % m = u.2))

private theorem powerSound {b m : ℕ} {t : List (ℕ × ℕ)} (h : ∀ u ∈ t, powerStep b m t u)
    (n y : ℕ) (hy : (n, y) ∈ t) : b ^ n % m = y := by
  induction n using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    rcases h _ hy with ⟨hz, h⟩ | ⟨⟨i, z⟩, hi, hlt, hs⟩
    · change n = 0 at hz
      rwa [hz, pow_zero]
    have hi' := ih i hlt z hi
    dsimp only at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pow_add, Nat.mul_mod, hi']
    · rw [pow_succ, pow_add, Nat.mul_mod, Nat.mul_mod (b ^ i), hi',
        ← Nat.mul_mod (z * z)]

private theorem Cert.power {n : A → ℕ} (hx : Read x) (hn : Read n) (hm : Read m) (hy : Read y) :
    Cert fun a => x a ^ n a % m a = y a := by
  have check : Cert fun z : (A × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      powerStep (x z.1.1) (m z.1.1) z.1.2 z.2 := by
    have u : Read (fun z : (A × List (ℕ × ℕ)) × (ℕ × ℕ) => z.2) := Read.input.snd
    have v : Read (fun z : ((A × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => z.2) := Read.input.snd
    have hd := v.fst.add v.fst
    have hs := v.snd.mul v.snd
    unfold powerStep
    refine ((u.fst.eq (.const 0)).cert.and (Cert.rem (.const 1) hm.up.up u.snd)).or ?_
    apply Cert.any Read.input.fst.snd
    exact (v.fst.lt u.fst.up).cert.and
      (((hd.eq u.fst.up).cert.and (Cert.rem hs hm.up.up.up u.snd.up)).or
        (((hd.add (.const 1)).eq u.fst.up).cert.and
          (Cert.rem (hs.mul hx.up.up.up) hm.up.up.up u.snd.up)))
  have hsize := (((Small.const 2).mul hn.size).add (hm.add (hy.add (.const 1))).size).add (.const 1)
  refine Cert.via ((hn.size.add (.const 1)).mul (((Small.const 2).mul hsize).add (.const 1)))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (R := fun a t => (∃ u ∈ t, u.1 = n a ∧ u.2 = y a) ∧ ∀ u ∈ t, powerStep (x a) (m a) t u)
    ((Cert.any Read.input.snd (P := fun z u => u.1 = n z.1 ∧ u.2 = y z.1)
      ((Read.input.snd.fst.eq hn.up.up).cert.and (Read.input.snd.snd.eq hy.up.up).cert)).and
      (Cert.all Read.input.snd (P := fun z u => powerStep (x z.1) (m z.1) z.2 u) check)) ?_ ?_
  · rintro a t ⟨⟨⟨i, z⟩, hu, hi, hz⟩, h⟩
    exact powerSound h _ _ (by simpa only [← hi, ← hz] using hu)
  · intro a ha
    obtain ⟨l, hl, hlen, hc⟩ := halves (n a)
    let f (i : ℕ) := (i, x a ^ i % m a)
    refine ⟨l.map f, ?_, ⟨_, List.mem_map_of_mem hl, rfl, ha⟩, ?_⟩
    · apply (length_encode_list_le _ (2 * (n a).size + (m a + (y a + 1)).size + 1) ?_).trans
      · rw [List.length_map]; exact Nat.mul_le_mul_right _ hlen
      · intro u hu
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
        have hb : x a ^ i % m a ≤ m a + (y a + 1) := by
          rcases Nat.eq_zero_or_pos (m a) with hz | hp
          · rw [hz, Nat.mod_zero] at ha ⊢
            by_cases hx0 : x a = 0
            · cases i <;> simp [hx0]
            · have := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hx0) (hc i hi).1
              omega
          · exact (Nat.mod_lt _ hp).le.trans (Nat.le_add_right _ _)
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2
          (Nat.size_le_size (hc i hi).1)) (Nat.size_le_size hb)) 1
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · exact .inl ⟨rfl, by simp [f]⟩
      refine .inr ⟨f (i / 2), List.mem_map_of_mem (hc i hi).2,
        Nat.div_lt_self hp (by decide), ?_⟩
      have he : x a ^ (i / 2) % m a * (x a ^ (i / 2) % m a) % m a =
          x a ^ (i / 2 + i / 2) % m a := by rw [pow_add, ← Nat.mul_mod]
      rcases show i / 2 + i / 2 = i ∨ i / 2 + i / 2 + 1 = i by omega with h | h
      · exact .inl ⟨h, by rw [h] at he; exact he⟩
      · refine .inr ⟨h, ?_⟩
        dsimp only [f]
        rw [Nat.mul_mod, he, ← Nat.mul_mod, ← pow_succ, h]

/-! ### Primality -/

private theorem factorCount {l : List ℕ} (h : ∀ q ∈ l, 1 < q) : l.length ≤ l.prod.size := by
  have hle : 2 ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h q (by simp)) (ih fun r hr => h r (by simp [hr]))
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hle.trans (Nat.lt_size_self _).le))

private theorem Cert.factors (hx : Read x) {P : A → ℕ → Prop}
    (h : Cert fun z : A × ℕ => P z.1 z.2) :
    Cert fun a => ∃ l : List ℕ, (0 < x a ∧ l.prod = x a) ∧ ∀ q ∈ l, 1 < q ∧ P a q := by
  have hp := Cert.product (Read.input.snd (A := A × List ℕ) (f := id)) hx.up id
    (Read.input.fst.eq Read.input.snd).cert
  simp only [List.map_id] at hp
  refine Cert.via (hx.size.mul (((Small.const 2).mul hx.size).add (.const 1)))
    (polyDecodable_list polyDecodable_nat)
    (R := fun a l => (0 < x a ∧ l.prod = x a) ∧ ∀ q ∈ l, 1 < q ∧ P a q)
    (hp.and (Cert.all Read.input.snd (P := fun z q => 1 < q ∧ P z.1 q)
      (((Read.const 1).lt Read.input.snd).cert.and
        (h.comp (Read.input.fst.fst.pair Read.input.snd))))) (fun _ l hl => ⟨l, hl⟩) ?_
  rintro a ⟨l, ⟨hpos, he⟩, hl⟩
  refine ⟨l, ?_, ⟨hpos, he⟩, hl⟩
  rw [← he] at hpos ⊢
  exact (list_nat_encode_length_le _ _ (fun _ hq =>
    Nat.size_le_size (Nat.le_of_dvd hpos (List.dvd_prod hq)))).trans
      (Nat.mul_le_mul_right _ (factorCount fun q hq => (hl q hq).1))

private def lucasStep (t : List ℕ) (p : ℕ) : Prop :=
  1 < p ∧ ∃ d ≤ p, d + 1 = p ∧ ∃ b ≤ p, b ^ d % p = 1 ∧
    ∃ l : List ℕ, (0 < d ∧ l.prod = d) ∧ ∀ q ∈ l, 1 < q ∧
      q ∈ t ∧ q < p ∧ ∃ e ≤ d, q * e = d ∧ ∃ r ≤ p, b ^ e % p = r ∧ r ≠ 1

private theorem certLucas : Cert fun z : List ℕ × ℕ => lucasStep z.1 z.2 := by
  unfold lucasStep
  have p : Read (fun z : List ℕ × ℕ => z.2) := Read.input.snd
  refine ((Read.const 1).lt p).cert.and (Cert.bounded p ?_)
  have d : Read (fun z : (List ℕ × ℕ) × ℕ => z.2) := Read.input.snd
  refine ((d.add (.const 1)).eq p.up).cert.and (Cert.bounded p.up ?_)
  have b : Read (fun z : ((List ℕ × ℕ) × ℕ) × ℕ => z.2) := Read.input.snd
  refine (Cert.power b d.up p.up.up (.const 1)).and (Cert.factors d.up ?_)
  have q : Read (fun z : (((List ℕ × ℕ) × ℕ) × ℕ) × ℕ => z.2) := Read.input.snd
  refine (q.mem Read.input.fst.fst.fst.fst).cert.and ((q.lt p.up.up.up).cert.and
    (Cert.bounded d.up.up ?_))
  refine ((q.up.mul Read.input.snd).eq d.up.up.up).cert.and (Cert.bounded p.up.up.up.up ?_)
  exact (Cert.power b.up.up.up Read.input.fst.snd p.up.up.up.up.up Read.input.snd).and
    (Read.input.snd.eq (.const 1)).neg.cert

private theorem lucasEq {p : ℕ} (hp : 1 < p) (b d : ℕ) :
    (b : ZMod p) ^ d = 1 ↔ b ^ d % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff, Nat.ModEq,
    Nat.mod_eq_of_lt hp]

private theorem lucasSound {t : List ℕ} (h : ∀ p ∈ t, lucasStep t p) (p : ℕ) (hp : p ∈ t) :
    p.Prime := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    obtain ⟨h1, d, -, hd, b, -, hb, l, ⟨-, hl⟩, hf⟩ := h p hp
    have he : p - 1 = d := by omega
    apply lucas_primality p (b : ZMod p) (by rw [he, lucasEq h1]; exact hb)
    intro q hq hdiv
    rw [he, ← hl] at hdiv
    obtain ⟨u, hu, hqu⟩ := hq.prime.exists_mem_multiset_dvd (s := (l : Multiset ℕ)) hdiv
    obtain ⟨-, ht, hu', e, -, hmul, r, -, hr, hn⟩ := hf u hu
    have := ih u hu' ht
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq this).mp hqu
    rw [he, Nat.div_eq_of_eq_mul_right hq.pos hmul.symm, ne_eq, lucasEq h1, hr]
    exact hn

private theorem lucasComplete {t : List ℕ} {p : ℕ} (hp : p.Prime)
    (hc : ∀ q ∈ (p - 1).primeFactorsList, q ∈ t) : lucasStep t p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨b, hb, hk⟩ := reverse_lucas_primality p hp
  have h1 := hp.one_lt
  have hpos : 0 < p - 1 := by omega
  refine ⟨h1, p - 1, by omega, by omega, b.val, b.val_lt.le, ?_, _,
    ⟨hpos, Nat.prod_primeFactorsList hpos.ne'⟩, fun q hq => ?_⟩
  · rwa [← lucasEq h1, ZMod.natCast_zmod_val]
  · have hd := Nat.dvd_of_mem_primeFactorsList hq
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    refine ⟨hqp.one_lt, hc q hq, (Nat.le_of_dvd hpos hd).trans_lt (by omega),
      _, Nat.div_le_self _ _, Nat.mul_div_cancel' hd, _, (Nat.mod_lt _ hp.pos).le, rfl, ?_⟩
    rw [ne_eq, ← lucasEq h1, ZMod.natCast_zmod_val]
    exact hk q hqp hd

private theorem primeLayers (k n : ℕ) (l : List ℕ) (hprod : l.prod ≤ n)
    (hl : ∀ p ∈ l, Nat.Prime p ∧ p - 1 < 2 ^ k) :
    ∃ t : List ℕ, l ⊆ t ∧ t.length ≤ k * n.size ∧
      ∀ p ∈ t, p ≤ n ∧ p.Prime ∧ ∀ q ∈ (p - 1).primeFactorsList, q ∈ t := by
  induction k generalizing l with
  | zero =>
    have : l = [] := by
      by_contra h
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l h
      obtain ⟨h1, h2⟩ := hl p hp
      have := h1.two_le
      rw [pow_zero] at h2
      omega
    exact ⟨[], by simp [this]⟩
  | succ k ih =>
    let children (p : ℕ) := (p - 1).primeFactorsList
    have hp : (l.flatMap children).prod ≤ l.prod := by
      clear hprod
      induction l with
      | nil => simp
      | cons p l ih =>
        have h1 := (hl p (by simp)).1.one_lt
        rw [List.flatMap_cons, List.prod_append, List.prod_cons]
        apply Nat.mul_le_mul _ (ih fun q hq => hl q (by simp [hq]))
        unfold children
        rw [Nat.prod_primeFactorsList (by omega)]
        omega
    have hch : ∀ q ∈ l.flatMap children, Nat.Prime q ∧ q - 1 < 2 ^ k := by
      intro q hq
      obtain ⟨p, hpl, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨hpr, hlt⟩ := hl p hpl
      rw [pow_succ] at hlt
      have h1 := hpr.one_lt
      have hq' := Nat.prime_of_mem_primeFactorsList hq
      have hd := Nat.dvd_of_mem_primeFactorsList hq
      have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hd
      refine ⟨hq', ?_⟩
      rcases hd with ⟨u, hu⟩
      rcases lt_or_ge u 2 with h | h
      · interval_cases u
        · simp at hu; omega
        · rw [mul_one] at hu
          have := hq'.two_le
          obtain ⟨v, hv⟩ := hpr.odd_of_ne_two (by omega)
          have he := hq'.even_iff.mp ⟨v, by omega⟩
          omega
      · have := Nat.mul_le_mul_left q h
        omega
    obtain ⟨t, ht, hlen, hs⟩ := ih _ (hp.trans hprod) hch
    have hcnt := (factorCount (l := l) fun p hp => (hl p hp).1.one_lt).trans
      (Nat.size_le_size hprod)
    refine ⟨l ++ t, List.subset_append_left _ _,
      by rw [List.length_append, Nat.succ_mul]; omega, ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · have hpos : 0 < l.prod := by
        apply List.prod_pos
        exact fun q hq => (hl q hq).1.pos
      exact ⟨(Nat.le_of_dvd hpos (List.dvd_prod h)).trans hprod, (hl p h).1,
        fun q hq => List.mem_append_right _ (ht (List.mem_flatMap.mpr ⟨p, h, hq⟩))⟩
    · obtain ⟨hpn, hpr, hc⟩ := hs p h
      exact ⟨hpn, hpr, fun q hq => List.mem_append_right _ (hc q hq)⟩

private theorem Cert.prime (hx : Read x) : Cert fun a => Nat.Prime (x a) := by
  refine Cert.via ((hx.size.mul hx.size).mul (((Small.const 2).mul hx.size).add (.const 1)))
    (polyDecodable_list polyDecodable_nat) (R := fun a t => x a ∈ t ∧ ∀ p ∈ t, lucasStep t p)
    ((hx.up.mem Read.input.snd).cert.and (Cert.all Read.input.snd
      (P := fun z p => lucasStep z.2 p) (certLucas.comp (Read.input.fst.snd.pair Read.input.snd))))
    (fun _ _ h => lucasSound h.2 _ h.1) ?_
  intro a ha
  obtain ⟨t, ht, hlen, hs⟩ := primeLayers (x a).size (x a) [x a] (by simp) (by
    simpa using And.intro ha ((Nat.sub_le (x a) 1).trans_lt (Nat.lt_size_self (x a))))
  refine ⟨t, ?_, ht (by simp), fun p hp => lucasComplete (hs p hp).2.1 (hs p hp).2.2⟩
  exact (list_nat_encode_length_le _ _ (fun p hp => Nat.size_le_size (hs p hp).1)).trans
    (Nat.mul_le_mul_right _ hlen)

/-! ### Completeness of the local roots -/

private def ClosedStep (a m d : ℕ) (l : List ℕ) : Prop :=
  ∀ u ∈ l, (u + d) ^ 2 ≡ a [MOD m] → (u + d) % m ∈ l

private theorem fill {a m c d x y : ℕ} {l : List ℕ}
    (hm : c * d = m) (hc : c ∣ d) (hx : x ∈ l) (hxl : x < m)
    (hroot : x ^ 2 ≡ a [MOD m]) (hy : y < m) (he : x ≡ y [MOD d])
    (hz : y + x ≡ 0 [MOD c]) (hstep : ClosedStep a m d l) : y ∈ l := by
  have hdm : d ∣ m := hm ▸ dvd_mul_left _ _
  have hsum : c ∣ x + x := Nat.modEq_zero_iff_dvd.mp
    (((he.of_dvd hc).add_right x).trans hz)
  have walk (k : ℕ) : (x + d * k) % m ∈ l := by
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt hxl] using hx
    | succ k ih =>
      have heq : (x + d * k) % m + d ≡ x + d * (k + 1) [MOD m] := by
        rw [Nat.mul_succ, ← add_assoc]
        exact (Nat.mod_modEq _ _).add_right _
      have hsq : x ^ 2 ≡ (x + d * (k + 1)) ^ 2 [MOD m] := by
        rw [Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (Nat.le_add_right _ _) _), Nat.sq_sub_sq,
          Nat.add_sub_cancel_left, add_right_comm, ← hm]
        exact Nat.mul_dvd_mul (dvd_add hsum (hc.trans (dvd_mul_right _ _))) (dvd_mul_right _ _)
      exact (show _ % m = _ % m from heq) ▸
        hstep _ ih ((heq.pow 2).trans (hsq.symm.trans hroot))
  have hym : y + m ≡ y [MOD m] := Nat.add_mod_right _ _
  have he' := he.trans (hym.symm.of_dvd hdm)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega : x ≤ y + m)).mp he'
  simpa only [← hk, Nat.add_sub_of_le (by omega : x ≤ y + m), Nat.add_mod_right,
    Nat.mod_eq_of_lt hy] using walk k

private theorem allRoots {a p e : ℕ} {l : List ℕ} (hp : p.Prime)
    (hl : ∀ u ∈ l, u < p ^ e ∧ u ^ 2 ≡ a [MOD p ^ e])
    (hpair : ∃ x ∈ l, ∃ z ∈ l, x + z ≡ 0 [MOD p ^ e])
    (hs : ∀ d, d ∣ p ^ e → ClosedStep a (p ^ e) d l) :
    ∀ y < p ^ e, y ^ 2 ≡ a [MOD p ^ e] → y ∈ l := by
  rintro y hy hroot
  obtain ⟨x, hx, z, hz, hxz⟩ := hpair
  obtain ⟨hxl, hxr⟩ := hl _ hx
  obtain ⟨hzl, hzr⟩ := hl _ hz
  let m := p ^ e
  have hym : y + m ≡ y [MOD m] := Nat.add_mod_right _ _
  have hd : x ^ 2 ≡ (y + m) ^ 2 [MOD m] := hxr.trans (hroot.symm.trans (hym.symm.pow 2))
  have hle : x ≤ y + m := by unfold m; omega
  rw [Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle _), Nat.sq_sub_sq, Nat.dvd_mul] at hd
  obtain ⟨c, d, hsum, hdiff, he⟩ := hd
  have hc : c ∣ m := he ▸ dvd_mul_right _ _
  have hd : d ∣ m := he ▸ dvd_mul_left _ _
  have hxy := ((Nat.modEq_iff_dvd' hle).mpr hdiff).trans (hym.of_dvd hd)
  have hyx := ((hym.symm.of_dvd hc).add_right x).trans (Nat.modEq_zero_iff_dvd.mpr hsum)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp hc
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hd
  rcases le_total i j with hij | hji
  · exact fill he (by rw [hi, hj]; exact Nat.pow_dvd_pow _ hij) hx hxl hxr hy hxy hyx (hs _ hd)
  · have hzy : z ≡ y [MOD c] := (Nat.ModEq.refl x).add_left_cancel
      ((hxz.of_dvd hc).trans (by rw [add_comm]; exact hyx.symm))
    exact fill ((mul_comm _ _).trans he) (by rw [hi, hj]; exact Nat.pow_dvd_pow _ hji)
      hz hzl hzr hy hzy ((hxy.symm.add_right z).trans (hxz.of_dvd hd)) (hs _ hc)

private theorem opposite {a m w : ℕ} {l : List ℕ} (hm : 0 < m) (hw : w ^ 2 ≡ a [MOD m])
    (hl : ∀ u < m, u ^ 2 ≡ a [MOD m] → u ∈ l) : ∃ x ∈ l, ∃ z ∈ l, x + z ≡ 0 [MOD m] := by
  let x := w % m
  let z := (m - x) % m
  have hx := Nat.mod_lt w hm
  have he : x ^ 2 ≡ a [MOD m] := ((Nat.mod_modEq w m).pow 2).trans hw
  have hz : x + z ≡ 0 [MOD m] := by
    apply ((Nat.mod_modEq (m - x) m).add_left x).trans
    rw [Nat.add_sub_of_le hx.le, Nat.modEq_zero_iff_dvd]
  refine ⟨x, hl _ hx he, z, hl _ (Nat.mod_lt _ hm) (Nat.ModEq.trans ?_ he), hz⟩
  rw [pow_two, pow_two]
  have h₁ : z * z + x * z ≡ 0 [MOD m] := by
    simpa only [add_mul, zero_mul, add_comm] using hz.mul_right z
  have h₂ : x * x + x * z ≡ 0 [MOD m] := by
    simpa only [mul_add, mul_zero] using hz.mul_left x
  exact (Nat.ModEq.refl _).add_right_cancel (h₁.trans h₂.symm)

-- Compare two certified remainders. In particular a negative answer needs no appeal to
-- closure of NP under complementation.
private theorem Cert.notCong (hx : Read x) (hy : Read y) (hm : Read m) :
    Cert fun a => ¬x a ≡ y a [MOD m a] := by
  refine (Cert.bounded hx (P := fun a r => x a % m a = r ∧
    ∃ s ≤ y a, y a % m a = s ∧ r ≠ s) ((Cert.rem hx.up hm.up Read.input.snd).and
      (Cert.bounded hy.up (P := fun z s => y z.1 % m z.1 = s ∧ z.2 ≠ s)
        ((Cert.rem hy.up.up hm.up.up Read.input.snd).and
          (Read.input.fst.snd.eq Read.input.snd).neg.cert)))).iff ?_
  intro a
  constructor
  · rintro ⟨r, -, rfl, s, -, rfl, h⟩; exact h
  · exact fun h => ⟨_, Nat.mod_le _ _, rfl, _, Nat.mod_le _ _, rfl, h⟩

private theorem Cert.closedStep {l : A → List ℕ} (hx : Read x) (hm : Read m) (hy : Read y)
    (hl : Read l) : Cert fun a => ClosedStep (x a) (m a) (y a) (l a) := by
  have hu : Read (fun z : A × ℕ => z.2 + y z.1) := Read.input.snd.add hy.up
  unfold ClosedStep
  apply Cert.all hl
  refine ((Cert.notCong (hu.mul hu) hx.up hm.up).or (Cert.bounded hu
    (P := fun z r => (z.2 + y z.1) % m z.1 = r ∧ r ∈ l z.1)
    ((Cert.rem hu.up hm.up.up Read.input.snd).and (Read.input.snd.mem hl.up.up).cert))).iff ?_
  intro z
  rw [pow_two]
  constructor
  · rintro (h | ⟨r, -, rfl, hr⟩) he
    · exact (h he).elim
    · exact hr
  · intro h
    by_cases he : (z.2 + y z.1) * (z.2 + y z.1) ≡ x z.1 [MOD m z.1]
    · exact Or.inr ⟨_, Nat.mod_le _ _, rfl, h he⟩
    · exact Or.inl he

private abbrev Entry := ℕ × ℕ × List ℕ

-- In a yes-instance the prime power is bounded by the supplied modulus, and at least one
-- local root exists. Both conditions are necessary for the certificate below.
private def Local (a b : ℕ) (t : Entry) : Prop :=
  FactorEntryWellFormed a t ∧ t.1 ^ t.2.1 ≤ b ∧ ∃ w : ℕ, w ^ 2 ≡ a [MOD t.1 ^ t.2.1]

private def LocalCheck (a b : ℕ) (t : Entry) (m : ℕ) (ds : List ℕ) : Prop :=
  t.1.Prime ∧ 0 < t.2.1 ∧ t.1 ^ t.2.1 % 0 = m ∧ m ≤ b ∧ t.2.2.Nodup ∧
    (∀ u ∈ t.2.2, u < m ∧ u * u ≡ a [MOD m]) ∧
    (∃ u ∈ t.2.2, ∃ z ∈ t.2.2, u + z ≡ 0 [MOD m]) ∧
    1 ∈ ds ∧ ∀ d ∈ ds, (d = m ∨ d * t.1 ∈ ds) ∧ ClosedStep a m d t.2.2

private theorem localSound {a b m : ℕ} {t : Entry} {ds : List ℕ}
    (h : LocalCheck a b t m ds) : Local a b t := by
  obtain ⟨hp, he, hm, hle, hn, hl, hpair, h1, hc⟩ := h
  rw [Nat.mod_zero] at hm
  subst m
  simp only [← pow_two] at hl
  have hs (d : ℕ) (hd : d ∣ t.1 ^ t.2.1) : ClosedStep a (t.1 ^ t.2.1) d t.2.2 := by
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    clear hd
    apply (hc _ _).2
    induction i with
    | zero => simpa using h1
    | succ i ih =>
      rw [pow_succ]
      exact (hc _ (ih (by omega))).1.resolve_left (Nat.pow_lt_pow_right hp.one_lt hi).ne
  refine ⟨⟨hp, he, hn, hl, allRoots hp hl hpair hs⟩, hle, ?_⟩
  obtain ⟨u, hu, -⟩ := hpair
  exact ⟨u, (hl u hu).2⟩

private theorem localComplete {a b : ℕ} {t : Entry} (h : Local a b t) :
    ∃ ds : List ℕ, (bitEncode ds).length ≤ (b.size + 1) * (2 * b.size + 1) ∧
      ∃ m ≤ b, LocalCheck a b t m ds := by
  obtain ⟨⟨hp, he, hn, hl, hr⟩, hb, w, hw⟩ := h
  let m := t.1 ^ t.2.1
  have hm : 0 < m := pow_pos hp.pos _
  let ds := (List.range (t.2.1 + 1)).map (fun i => t.1 ^ i)
  have mem (i : ℕ) (hi : i ≤ t.2.1) : t.1 ^ i ∈ ds :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  refine ⟨ds, ?_, m, hb, hp, he, Nat.mod_zero _, hb, hn, by simpa only [pow_two] using hl,
    opposite hm hw hr, by simpa using mem 0 (Nat.zero_le _), ?_⟩
  · have hlen := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp.two_le t.2.1).trans (hb.trans (Nat.lt_size_self b).le))
    apply (list_nat_encode_length_le ds b.size ?_).trans
    · apply Nat.mul_le_mul_right
      simpa [ds] using hlen
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
      exact Nat.size_le_size ((Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ
        (List.mem_range.mp hi))).trans hb)
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    constructor
    · rcases (Nat.le_of_lt_succ (List.mem_range.mp hi)).eq_or_lt with rfl | hi
      · exact Or.inl rfl
      · exact Or.inr (by rw [← pow_succ]; exact mem _ hi)
    · intro u _ hu
      exact hr _ (Nat.mod_lt _ hm) (((Nat.mod_modEq _ m).pow 2).trans hu)

private theorem Cert.localEntry {f : A → Entry} (hx : Read x) (hy : Read y) (hf : Read f) :
    Cert fun a => Local (x a) (y a) (f a) := by
  refine Cert.via ((hy.size.add (.const 1)).mul (((Small.const 2).mul hy.size).add (.const 1)))
    (polyDecodable_list polyDecodable_nat)
    (R := fun a ds => ∃ m ≤ y a, LocalCheck (x a) (y a) (f a) m ds) (Cert.bounded hy.up ?_)
    (fun _ _ ⟨_, _, h⟩ => localSound h) (fun _ => localComplete)
  have hm : Read (fun z : (A × List ℕ) × ℕ => z.2) := Read.input.snd
  have ds : Read (fun z : (A × List ℕ) × ℕ => z.1.2) := Read.input.fst.snd
  have ht : Read (fun z : (A × List ℕ) × ℕ => f z.1.1) := hf.up.up
  have u : Read (fun z : ((A × List ℕ) × ℕ) × ℕ => z.2) := Read.input.snd
  have l := ht.snd.snd
  unfold LocalCheck
  refine (Cert.prime ht.fst).and (((Read.const 0).lt ht.snd.fst).cert.and
    ((Cert.power ht.fst ht.snd.fst (.const 0) hm).and ((hm.le hy.up.up).cert.and
      (l.nodup.cert.and (Cert.and (Cert.all l ?_) (Cert.and (Cert.any l ?_)
        (((Read.const 1).mem ds).cert.and (Cert.all ds ?_))))))))
  · exact (u.lt hm.up).cert.and (Cert.cong (u.mul u) hx.up.up.up hm.up)
  · apply Cert.any l.up
    exact Cert.cong (u.up.add Read.input.snd) (.const 0) hm.up.up
  · exact ((u.eq hm.up).cert.or ((u.mul ht.fst.up).mem ds.up).cert).and
      (Cert.closedStep hx.up.up.up hm.up u l.up)

/-! ### The complete verifier -/

private theorem distinctPrimes : Cert fun l : List Entry => (l.map Prod.fst).Nodup := by
  have hi : Read (fun z : (List Entry × ℕ) × ℕ => z.1.2) := Read.input.fst.snd
  have hj : Read (fun z : (List Entry × ℕ) × ℕ => z.2) := Read.input.snd
  have hl : Read (fun z : (List Entry × ℕ) × ℕ => z.1.1) := Read.input.fst.fst
  refine (Cert.before Read.input (P := fun l i => ∀ j < l.length,
    i = j ∨ (l[i]?.getD default).1 ≠ (l[j]?.getD default).1)
    (Cert.before Read.input.fst (P := fun z j => z.2 = j ∨
      (z.1[z.2]?.getD default).1 ≠ (z.1[j]?.getD default).1)
      ((hi.eq hj).cert.or ((hl.get hi).fst.eq (hl.get hj).fst).neg.cert))).iff ?_
  intro l
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h i j he
    have hi : i.val < l.length := by simpa using i.isLt
    have hj : j.val < l.length := by simpa using j.isLt
    apply Fin.ext
    apply (h i hi j hj).resolve_right
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using he
  · intro h i hi j hj
    refine or_iff_not_imp_right.mpr ?_
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, not_not]
    intro he
    exact congrArg Fin.val (h (a₁ := ⟨i, by simpa⟩) (a₂ := ⟨j, by simpa⟩)
      (by simpa using he))

private def Extra (i : QuadraticCongruencesFactoredInstance) : Prop :=
  (∀ t ∈ i.2, Local i.1.1 i.1.2.1 t) ∧ (i.2.map Prod.fst).Nodup ∧
    0 < i.1.2.1 ∧ (i.2.map fun t => t.1 ^ t.2.1).prod = i.1.2.1

private theorem certExtra : Cert Extra := by
  have i : Read (fun i : QuadraticCongruencesFactoredInstance => i) := Read.input
  have hpow : Cert fun z : Entry × ℕ => z.1.1 ^ z.1.2.1 = z.2 := by
    simpa only [Nat.mod_zero] using (Cert.power
      (show Read fun z : Entry × ℕ => z.1.1 from Read.input.fst.fst)
      Read.input.fst.snd.fst (.const 0) Read.input.snd)
  unfold Extra
  exact (Cert.all i.snd (P := fun j t => Local j.1.1 j.1.2.1 t)
    (Cert.localEntry i.fst.fst.up i.fst.snd.fst.up Read.input.snd)).and
      ((distinctPrimes.comp i.snd).and (Cert.product i.snd i.fst.snd.fst
        (fun t => t.1 ^ t.2.1) hpow))

private theorem verdict {s : Bits} {i : QuadraticCongruencesFactoredInstance}
    (h : bitDecode s = some i) : quadraticCongruencesFactoredDec s ↔
      QuadraticCongruences.quadraticCongruencesDec (firstFrame s) ∧ Extra i := by
  simp only [quadraticCongruencesFactoredDec, h, QuadraticCongruences.quadraticCongruencesDec,
    (decode_pair_fields h).1, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hw, hf, hn, he⟩, hfeas⟩
    refine ⟨⟨hw, hfeas⟩, fun t ht => ?_, hn, hw.2.1, he⟩
    have hd : t.1 ^ t.2.1 ∣ i.1.2.1 := by
      rw [← he]
      exact List.dvd_prod (List.mem_map_of_mem ht)
    obtain ⟨w, -, -, hm⟩ := hfeas
    exact ⟨hf t ht, Nat.le_of_dvd hw.2.1 hd, w, hm.of_dvd hd⟩
  · rintro ⟨⟨hw, hfeas⟩, hf, hn, -, he⟩
    exact ⟨⟨hw, fun t ht => (hf t ht).1, hn, he⟩, hfeas⟩

/-- **QUADRATIC CONGRUENCES with a factored modulus belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem quadraticCongruencesFactored_mem_NP :
    quadraticCongruencesFactoredDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, V, hV, hv⟩ := QuadraticCongruences.quadraticCongruences_mem_NP
  obtain ⟨W, _, _, R, hd, htest, hs, q, hq⟩ := certExtra
  obtain ⟨check, hc, he⟩ := htest.compile
  let verify (r : Bits × Bits) :=
    let u := firstFrame r.1
    let w := firstFrame r.2
    let t := afterFrame r.2
    (bitDecode (α := QuadraticCongruencesFactoredInstance) r.1).isSome &&
      (decide (w.length ≤ p.eval u.length) && V (u, w)) &&
      ((bitDecode (α := W) t).isSome && check (delimit r.1 ++ t))
  -- Recheck the original verifier's own length bound, not merely the joint budget.
  have hpoly : IsPolyTime verify := by
    have dec := polyDecodable_nat
    have ha : PolyDecodable QuadraticCongruencesFactoredInstance :=
      polyDecodable_prod (polyDecodable_prod dec (polyDecodable_prod dec dec))
        (polyDecodable_list (polyDecodable_prod dec
          (polyDecodable_prod dec (polyDecodable_list dec))))
    have hun : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
    have hi := polyFirstFrame.comp hun
    have hu := hi.comp polyFirstFrame
    have hw := (polyAfterFrame.comp hun).comp polyFirstFrame
    have ht := (polyAfterFrame.comp hun).comp polyAfterFrame
    open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
      have hlen := (polyPair (hu.comp (polySize p)) hw).comp polyLengthLe
    have h := combine Bool.and (combine Bool.and (ha _ hi)
      (combine Bool.and hlen ((polyPair hu hw).comp hV)))
      (combine Bool.and (hd _ ht) ((polyPack hi ht).comp hc))
    refine polyFromRaw h fun ⟨s, w⟩ => ?_
    rw [show bitEncode (s, w) = delimit (bitEncode s) ++ bitEncode w from rfl]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
      List.length_replicate]
    rfl
  refine ⟨2 * p + 1 + q, verify, hpoly, fun s => ?_⟩
  cases h : bitDecode (α := QuadraticCongruencesFactoredInstance) s with
  | none => simp [quadraticCongruencesFactoredDec, verify, h]
  | some i =>
    rw [verdict h, hv]
    constructor
    · rintro ⟨⟨w, hw, hVw⟩, hi⟩
      obtain ⟨t, ht, hR⟩ := hq s i h hi
      refine ⟨delimit w ++ bitEncode t, ?_, ?_⟩
      · have hl := length_frames s
        have hu : (firstFrame s).length ≤ s.length := by omega
        have := hw.trans (TM2Composition.eval_mono p hu)
        simp [length_delimit]; omega
      · have := (he (delimit s ++ bitEncode t) (i, t)
          (by simp [KAnonymity.bitDecode_pair, h])).mpr hR
        simp [verify, h, hw, hVw, this]
    · rintro ⟨w, -, hw⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨-, hlen, hVw⟩, ht, hcheck⟩ := hw
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ht
      have hdec : bitDecode (delimit s ++ afterFrame w) = some (i, t) := by
        simp [KAnonymity.bitDecode_pair, h, ht]
      exact ⟨⟨_, hlen, hVw⟩, hs i t ((he _ _ hdec).mp hcheck)⟩

end MetaMathlibExt.Complexity.NPComplete.QuadraticCongruencesFactored
