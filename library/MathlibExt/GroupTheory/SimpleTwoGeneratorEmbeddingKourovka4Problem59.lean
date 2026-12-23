/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Basic.Countable.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Zorn

/-!
# Generating pairs for simple overgroups (Kourovka 4.59)

Given a countable group `C`, we can choose a simple group containing a copy of `C` and generated
by a pair of elements. A single generator does not suffice for all `C`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.59
(not read; unverified).

UnsolvedMath record UM-00700266 (`KOU-4.59`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.SimpleTwoGeneratorEmbeddingKourovka4Problem59Wanted

@[expose] public section

/-- Each countable group `C` admits an injective homomorphism into a simple group `S` with a
family of generators indexed by `Fin n`. -/
def EmbedsInSimpleNGenerated (n : ℕ) : Prop :=
  ∀ (C : Type) [Group C] [Countable C], ∃ (S : Type) (_ : Group S), IsSimpleGroup S ∧
    (∃ s : Fin n → S, Subgroup.closure (Set.range s) = ⊤) ∧ ∃ f : C →* S, Function.Injective f

/-- The set of positive `n` satisfying `EmbedsInSimpleNGenerated n` has minimum `2`
(Kourovka 4.59, P. Hall and D. M. Smirnov). -/
def leastSimpleEmbeddingGeneratorCountIsTwo : Prop :=
  IsLeast {n : ℕ | 0 < n ∧ EmbedsInSimpleNGenerated n} 2

end

open Equiv Function Subgroup

variable {C G H : Type} [Group C] [Group G] [Group H]

private def readAt (a x d : G) (n : ℕ) : G :=
  (x ^ (n + 1) * a)⁻¹ * d * (x ^ (n + 1) * a)

private lemma map_readAt (f : G →* H) (a x d : G) (n : ℕ) :
    f (readAt a x d n) = readAt (f a) (f x) (f d) n := by
  simp [readAt]

private lemma readAt_eq_one_iff (a x d : G) (n : ℕ) : readAt a x d n = 1 ↔ d = 1 := by
  rw [readAt, mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul, mul_inv_cancel]

-- A regular orbit on a distinguished fibre witnesses freeness of the chosen permutations.
private lemma free_of_orbit {I X : Type} (root : FreeGroup I → X) (hr : Injective root)
    (p : I → Perm X) (hp : ∀ i w, p i (root w) = root (FreeGroup.of i * w)) :
    Injective (FreeGroup.lift p) := by
  have act (u w : FreeGroup I) : FreeGroup.lift p u (root w) = root (u * w) := by
    induction u using FreeGroup.induction_on generalizing w with
    | one => simp
    | of i => rw [FreeGroup.lift_apply_of, hp]
    | inv_of i ih =>
      rw [map_inv]
      exact (Equiv.symm_apply_eq _).mpr (by rw [ih, mul_inv_cancel_left])
    | mul u v hu hv => rw [map_mul, Perm.mul_apply, hv, hu, mul_assoc]
  intro u v h
  apply hr
  simpa only [act, mul_one] using congrArg (fun e : Perm X => e (root 1)) h

private abbrev Slot (C : Type) [Group C] := C ⊕ {c : C // c ≠ 1}
private abbrev Word (C : Type) [Group C] := FreeGroup (Bool ⊕ Slot C)
private abbrev Space (C : Type) [Group C] := Option ℤ × C × Word C

private def root (w : Word C) : Space C := (none, 1, w)

noncomputable section

-- The first coordinate indexes fibres, the last carries the free group action.
private def skew (σ : Perm (Option ℤ)) (t : Option ℤ → C → Word C) : Perm (Space C) where
  toFun p := (σ p.1, p.2.1, t p.1 p.2.1 * p.2.2)
  invFun p := (σ.symm p.1, p.2.1, (t (σ.symm p.1) p.2.1)⁻¹ * p.2.2)
  left_inv p := by simp
  right_inv p := by simp

private def shift (s : Bool) : Perm (Space C) :=
  skew (optionCongr (Equiv.addRight 1)) fun z _ =>
    match z with
    | none => FreeGroup.of (.inl (!s))
    | some _ => 1

private def gate (s : Bool) (t : ℕ → Word C) : Perm (Space C) := by
  classical
  exact skew (swap none (some 0)) fun z c =>
    match z with
    | none => 1
    | some j => if j = 0 then FreeGroup.of (.inl s) else if c = 1 then t (j.toNat - 1) else 1

private def translate (g : C) : Perm (Space C) where
  toFun p := (p.1, if p.1 = none then p.2.1 else g * p.2.1, p.2.2)
  invFun p := (p.1, if p.1 = none then p.2.1 else g⁻¹ * p.2.1, p.2.2)
  left_inv := by rintro ⟨_ | z, c, w⟩ <;> simp
  right_inv := by rintro ⟨_ | z, c, w⟩ <;> simp

private def translations : C →* Perm (Space C) where
  toFun := translate
  map_one' := by ext p <;> simp [translate]
  map_mul' g h := by
    ext p <;> by_cases e : p.1 = none <;> simp [translate, e, mul_assoc]

variable (s : Bool) (t : ℕ → Word C)

private lemma gate_root (w : Word C) : gate s t (root w) = (some 0, 1, w) := by
  simp [gate, skew, root]

private lemma gate_square (w : Word C) :
    (gate s t ^ 2) (root w) = root (FreeGroup.of (.inl s) * w) := by
  rw [pow_two, Perm.mul_apply, gate_root]
  simp [gate, skew, root]

private lemma shift_root (w : Word C) :
    shift s (root w) = root (FreeGroup.of (.inl (!s)) * w) := rfl

private lemma enter (n : ℕ) (w : Word C) :
    ((shift s : Perm (Space C)) ^ n * gate s t) (root w) = (some (n : ℤ), 1, w) := by
  induction n with
  | zero => simp [gate_root]
  | succ n ih =>
    rw [pow_succ', mul_assoc, Perm.mul_apply, ih]
    simp [shift, skew]

open scoped Classical in
private lemma gate_pos (n : ℕ) (c : C) (w : Word C) :
    gate s t (some ((n + 1 : ℕ) : ℤ), c, w) =
      (some ((n + 1 : ℕ) : ℤ), c, (if c = 1 then t n else 1) * w) := by
  have hn : (n : ℤ) + 1 ≠ 0 := by omega
  simp [gate, skew, swap_apply_def, hn]

private lemma read_gate (n : ℕ) (w : Word C) :
    readAt (gate s t) (shift s) (gate s t) n (root w) = root (t n * w) := by
  rw [readAt, mul_assoc, Perm.mul_apply]
  apply (Equiv.symm_apply_eq _).mpr
  rw [Perm.mul_apply, enter, enter, gate_pos]
  simp

private lemma read_commutator (n : ℕ) (g : C) (hg : g ≠ 1) (w : Word C) :
    readAt (gate s t) (shift s) (gate s t * (translations g)⁻¹ * (gate s t)⁻¹ * translations g)
      n (root w) = root (t n * w) := by
  let p : Space C := (some ((n + 1 : ℕ) : ℤ), g, w)
  have hp : (gate s t)⁻¹ p = p := by
    apply (Equiv.symm_apply_eq _).mpr
    simp only [p, gate_pos, ite_eq_right hg, one_mul]
  rw [readAt, mul_assoc, Perm.mul_apply]
  apply (Equiv.symm_apply_eq _).mpr
  rw [Perm.mul_apply, enter, enter, Perm.mul_apply, Perm.mul_apply]
  have h : translations g (some ((n + 1 : ℕ) : ℤ), 1, w) = p := by
    simp [translations, translate, p]
  rw [h, hp, ← h, Perm.mul_apply, ← Perm.mul_apply (translations g)⁻¹, inv_mul_cancel,
    Perm.one_apply, gate_pos]
  simp

-- Each slot gives one mixed relation. The two extra letters identify each shift
-- with the square of the opposite gate.
private def letters (k : Slot C → ℕ) (s : Bool) (t : ℕ → Word C) :
    Bool ⊕ Slot C → Perm (Space C)
  | .inl b => if b = s then gate s t ^ 2 else shift s
  | .inr i =>
    let a := gate s t
    if s then readAt a (shift s) a (k i) else
      match i with
      | .inl g => readAt a (shift s) a (k (.inl g)) * translations g
      | .inr g => readAt a (shift s)
          (a * (translations g.val)⁻¹ * a⁻¹ * translations g.val) (k (.inr g))

private lemma free_letters (k : Slot C → ℕ) (ht : ∀ i, t (k i) = FreeGroup.of (.inr i)) :
    Injective (FreeGroup.lift (letters k s t)) := by
  apply free_of_orbit root (fun _ _ h => congrArg (fun x : Space C => x.2.2) h)
  rintro (b | i) w
  · cases s <;> cases b <;> simp [letters, gate_square, shift_root]
  cases s with
  | true => simp [letters, read_gate, ht]
  | false =>
    cases i with
    | inl g =>
      have h : translations g (root w) = root w := rfl
      simp only [letters, Bool.false_eq_true, ↓reduceIte, Perm.mul_apply, h, read_gate, ht]
    | inr g => simp [letters, read_commutator _ _ _ _ g.property, ht]

end

open Monoid.PushoutI in
private lemma amalgamate (C : Type) [Group C] [Countable C] :
    ∃ (G : Type) (_ : Group G) (a b : G) (f : C →* G), b ≠ 1 ∧
      (∀ g, ∃ n, readAt a (b ^ 2) a n * f g = readAt b (a ^ 2) b n) ∧
      ∀ g, g ≠ 1 → ∃ n,
        readAt a (b ^ 2) (a * (f g)⁻¹ * a⁻¹ * f g) n = readAt b (a ^ 2) b n := by
  obtain ⟨k, hk⟩ := exists_injective_nat (Slot C)
  let t : ℕ → Word C := extend k (fun i => FreeGroup.of (.inr i)) (fun _ => 1)
  have ht (i) : t (k i) = FreeGroup.of (.inr i) := hk.extend_apply _ _ _
  let φ (s : Bool) : Word C →* Perm (Space C) := FreeGroup.lift (letters k s t)
  let j (s : Bool) := of (G := fun _ => Perm (Space C)) (φ := φ) s
  have hj (s : Bool) : Injective (j s) :=
    of_injective (G := fun _ => Perm (Space C)) (φ := φ) (fun u => free_letters u t k ht) s
  have eq (i) : j false (letters k false t i) = j true (letters k true t i) := by
    have h := (of_apply_eq_base (G := fun _ => Perm (Space C)) φ false (FreeGroup.of i)).trans
      (of_apply_eq_base φ true (FreeGroup.of i)).symm
    simpa only [φ, FreeGroup.lift_apply_of] using h
  have hx : j false (shift false) = j true (gate true t) ^ 2 := by
    simpa [letters] using eq (.inl true)
  have hy : j true (shift true) = j false (gate false t) ^ 2 := by
    simpa [letters] using (eq (.inl false)).symm
  refine ⟨_, _, j false (gate false t), j true (gate true t), (j false).comp translations,
    ?_, ?_, ?_⟩
  · intro h
    have h' := (map_eq_one_iff _ (hj true)).mp h
    have hmove := gate_root true t 1
    rw [h'] at hmove
    simp [root] at hmove
  · intro g
    refine ⟨k (.inl g), ?_⟩
    simpa only [letters, Bool.false_eq_true, ↓reduceIte, map_mul, map_readAt, hx, hy,
      MonoidHom.comp_apply] using eq (.inr (.inl g))
  · intro g hg
    refine ⟨k (.inr ⟨g, hg⟩), ?_⟩
    simpa only [letters, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, map_readAt, hx, hy,
      MonoidHom.comp_apply] using eq (.inr (.inr ⟨g, hg⟩))

-- A nonidentity element normally generating the whole group survives in a simple quotient.
private lemma simple_quotient (b : G) (hb : b ≠ 1)
    (hgen : ∀ (N : Subgroup G) [N.Normal], b ∈ N → N = ⊤) :
    ∃ (S : Type) (_ : Group S) (q : G →* S), IsSimpleGroup S ∧ Surjective q ∧ q b ≠ 1 := by
  let P := {N : Subgroup G | N.Normal ∧ b ∉ N}
  have hbot : (⊥ : Subgroup G) ∈ P := ⟨inferInstance, hb⟩
  obtain ⟨N, _, ⟨hN, havoid⟩, hmax⟩ := zorn_le_nonempty₀ P (fun c hc chain x hx => by
    refine ⟨sSup c, ⟨sSup_normal c (fun M hM => (hc hM).1), ?_⟩, fun _ h => le_sSup h⟩
    intro h
    obtain ⟨M, hM, hbM⟩ := (mem_sSup_of_directedOn ⟨x, hx⟩ chain.directedOn).mp h
    exact (hc hM).2 hbM) ⊥ hbot
  let q := QuotientGroup.mk' N
  have hq : Surjective q := QuotientGroup.mk'_surjective _
  have hqb : q b ≠ 1 := mt (QuotientGroup.eq_one_iff b).mp havoid
  have : Nontrivial (G ⧸ N) := ⟨⟨q b, 1, hqb⟩⟩
  refine ⟨_, _, q, ⟨?_⟩, hq, hqb⟩
  intro K hK
  have hker : (⊥ : Subgroup (G ⧸ N)).comap q = N := QuotientGroup.ker_mk' N
  by_cases h : b ∈ K.comap q
  · right
    apply comap_injective hq
    rw [hgen _ h, comap_top]
  · left
    apply comap_injective hq
    have hle : N ≤ K.comap q := hker.ge.trans (comap_mono bot_le)
    rw [hker]
    exact le_antisymm (hmax ⟨inferInstance, h⟩ hle) hle

private lemma readAt_mem {K : Subgroup G} {a b : G} (ha : a ∈ K) (hb : b ∈ K) (n : ℕ) :
    readAt a (b ^ 2) a n ∈ K := by
  have h := K.mul_mem (K.pow_mem (K.pow_mem hb 2) (n + 1)) ha
  exact K.mul_mem (K.mul_mem (K.inv_mem h) ha) h

private lemma two_generated : EmbedsInSimpleNGenerated 2 := by
  intro C _ _
  obtain ⟨G, _, a, b, f, hb, encode, detect⟩ := amalgamate C
  let K := closure ({a, b} : Set G)
  let u : K := ⟨a, subset_closure (by simp)⟩
  let v : K := ⟨b, subset_closure (by simp)⟩
  have hgen : closure ({u, v} : Set K) = ⊤ := by
    have h : K.subtype ⁻¹' ({a, b} : Set G) = {u, v} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
      rfl
    rw [← h]
    exact closure_preimage_eq_top _
  have hmem (g : C) : f g ∈ K := by
    obtain ⟨n, hn⟩ := encode g
    apply (K.mul_mem_cancel_left (readAt_mem u.property v.property n)).mp
    rw [hn]
    exact readAt_mem v.property u.property n
  let e := f.codRestrict K hmem
  have hnormal (N : Subgroup K) [hN : N.Normal] (hv : v ∈ N) : N = ⊤ := by
    obtain ⟨n, hn⟩ := encode 1
    rw [map_one, mul_one] at hn
    have h : readAt u (v ^ 2) u n = readAt v (u ^ 2) v n := Subtype.ext hn
    have hu : u ∈ N := by
      have hm : readAt u (v ^ 2) u n ∈ N := h.symm ▸ hN.conj_mem' v hv _
      rw [readAt, hN.mem_comm_iff, ← mul_assoc, mul_inv_cancel, one_mul] at hm
      exact hm
    apply top_unique
    rw [← hgen, closure_le]
    exact Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
  obtain ⟨S, _, q, hs, hq, hqv⟩ := simple_quotient v (fun h => hb (congrArg Subtype.val h)) hnormal
  refine ⟨S, _, hs, ⟨fun i => if i = 0 then q u else q v, ?_⟩, q.comp e, ?_⟩
  · have h : closure (q '' ({u, v} : Set K)) = ⊤ := by
      rw [← MonoidHom.map_closure, hgen, map_top_of_surjective _ hq]
    apply top_unique
    rw [← h]
    apply closure_mono
    rw [Set.image_insert_eq, Set.image_singleton]
    exact Set.insert_subset ⟨0, rfl⟩ (Set.singleton_subset_iff.mpr ⟨1, rfl⟩)
  · apply (injective_iff_map_eq_one _).mpr
    intro g hg
    by_contra h
    obtain ⟨n, hn⟩ := detect g h
    have hrel : readAt u (v ^ 2) (u * (e g)⁻¹ * u⁻¹ * e g) n = readAt v (u ^ 2) v n :=
      Subtype.ext hn
    change q (e g) = 1 at hg
    have him := congrArg q hrel
    simp only [map_readAt, map_mul, map_inv, hg, inv_one, mul_one, mul_inv_cancel] at him
    exact hqv ((readAt_eq_one_iff _ _ _ _).mp
      (him.symm.trans ((readAt_eq_one_iff _ _ _ _).mpr rfl)))

private lemma not_one_generated : ¬ EmbedsInSimpleNGenerated 1 := by
  intro h
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  obtain ⟨S, _, hs, ⟨s, hgen⟩, f, hf⟩ := h (Multiplicative ℤ)
  rw [Set.range_unique, ← zpowers_eq_closure] at hgen
  have : IsCyclic S := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, hgen⟩
  have : Finite S := Nat.finite_of_card_ne_zero (Group.is_simple_iff_prime_card.mp hs).ne_zero
  exact (Finite.of_injective f hf).false

/--
For each countable group `C`, there is a simple group `S` with a generating pair and an
injective homomorphism `C →* S`. For some countable `C`, no cyclic simple group admits such a map.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.59
(not read; unverified).

Resolution: A. P. Goryushkin, Imbedding of countable groups in 2-generated simple groups,
Math. Notes 16 (1974), 725-727, https://doi.org/10.1007/BF01105577.
-/
public theorem leastSimpleEmbeddingGeneratorCountIsTwo_holds :
    leastSimpleEmbeddingGeneratorCountIsTwo := by
  refine ⟨⟨by decide, two_generated⟩, ?_⟩
  rintro n ⟨hn, h⟩
  have : n ≠ 1 := fun e => not_one_generated (e ▸ h)
  omega

end MathlibExt.GroupTheory.SimpleTwoGeneratorEmbeddingKourovka4Problem59Wanted
