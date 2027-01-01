/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.Independent
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.CliqueCount
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.Completion
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.DenseToBinaryConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Emitting a numbered cubic graph from the padded mask
-/



namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness

open Set
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private structure Mask where
  m : ℕ
  n : ℕ
  bits : List Bool
  rows : 0 < m
  vars : 0 < n

-- The rank in a subset is a bounded count, not an arbitrary choice of enumeration.
private noncomputable def beforeKey {A : Type} (key : A → ℕ) (s : Set A) (x : A) :=
  {y | y ∈ s ∧ key y < key x}.ncard

private theorem before_lt {A : Type} [Finite A] {key : A → ℕ} {s : Set A} {x : A}
    (h : x ∈ s) : beforeKey key s x < s.ncard := by
  refine Set.ncard_lt_ncard ?_
  exact ⟨fun _ hy => hy.1, fun ht => (lt_irrefl _) (ht h).2⟩

private theorem before_inj {A : Type} [Finite A] {key : A → ℕ} (hi : Function.Injective key)
    {s : Set A} {x y : A} (hx : x ∈ s) (hy : y ∈ s)
    (he : beforeKey key s x = beforeKey key s y) : x = y := by
  have ord (u v : A) (hu : u ∈ s) (h : key u < key v) : beforeKey key s u < beforeKey key s v :=
    Set.ncard_lt_ncard ⟨fun _ hz => ⟨hz.1, hz.2.trans h⟩,
      fun hsub => (lt_irrefl _) (hsub (show u ∈ {w | w ∈ s ∧ key w < key v} from ⟨hu, h⟩)).2⟩
  rcases lt_trichotomy (key x) (key y) with h | h | h
  · exact ((ord _ _ hx h).ne he).elim
  · exact hi h
  · exact ((ord _ _ hy h).ne he.symm).elim

private noncomputable def numbered {A : Type} [Finite A] {key : A → ℕ}
    (hi : Function.Injective key) (s : Set A) : s ≃ Fin s.ncard := by
  classical
  letI := Fintype.ofFinite s
  let g (x : s) : Fin s.ncard := ⟨beforeKey key s x.val, before_lt x.property⟩
  apply Equiv.ofBijective g
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => Subtype.ext (before_inj hi x.property y.property (congrArg Fin.val h)), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

namespace Mask

private abbrev Vert (M : Mask) := Node M.m M.n
private abbrev Pin (M : Mask) := Vert M × Fin 3
private abbrev net (M : Mask) := tiled M.m M.n M.bits
private abbrev size (M : Mask) := M.m * (2 * M.n) * 262
private def label (M : Mask) : Vert M ≃ Fin (size M) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
private def pin (M : Mask) : Pin M ≃ Fin (size M * 3) :=
  (Equiv.prodCongr (label M) (Equiv.refl _)).trans finProdFinEquiv
private def code (M : Mask) (p : Pin M) : ℕ := (pin M p).val

variable (M : Mask)

private theorem code_inj : Function.Injective (code M) := Fin.val_injective.comp (pin M).injective

private noncomputable def rank (v w : Vert M) :=
  beforeKey (fun u => (label M u).val) ((net M).neighborSet v) w

private theorem rank_lt {v w : Vert M} (h : (net M).Adj v w) : rank M v w < 3 := by
  classical
  have hc : ((net M).neighborSet v).ncard ≤ 3 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    exact subcubic _ _ _ v
  exact lt_of_lt_of_le (before_lt (show w ∈ (net M).neighborSet v from h)) hc

private def Matched (p q : Pin M) : Prop :=
  (net M).Adj p.1 q.1 ∧ rank M p.1 q.1 = p.2.val ∧ rank M q.1 p.1 = q.2.val

private theorem flip {p q : Pin M} (h : Matched M p q) : Matched M q p :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem single {p q u : Pin M} (h : Matched M p q) (h' : Matched M p u) : q = u := by
  have he : q.1 = u.1 := before_inj (Fin.val_injective.comp (label M).injective)
    (s := (net M).neighborSet p.1) h.1 h'.1 (h.2.1.trans h'.2.1.symm)
  exact Prod.ext he (Fin.ext (by rw [← h.2.2, ← h'.2.2, he]))

private def Lead : Set (Pin M) := {p | ¬∃ q, Matched M p q ∧ code M q < code M p}
private def Spare : Set (Pin M) := {p | ¬∃ q, Matched M p q}

private theorem leader (p : Pin M) : ∃ q : Lead M, p = q.val ∨ Matched M p q.val := by
  by_cases h : p ∈ Lead M
  · exact ⟨⟨p, h⟩, .inl rfl⟩
  obtain ⟨q, hq, hl⟩ := not_not.mp (show ¬¬∃ q, Matched M p q ∧ code M q < code M p from h)
  refine ⟨⟨q, ?_⟩, .inr hq⟩
  rintro ⟨u, hu, he⟩
  rw [single M hu (flip M hq)] at he
  exact (not_lt_of_ge hl.le) he

private noncomputable def root (p : Pin M) : Lead M := (leader M p).choose
private theorem root_rel (p : Pin M) : p = (root M p).val ∨ Matched M p (root M p).val :=
  (leader M p).choose_spec

private theorem root_id (p : Lead M) : root M p = p := by
  rcases root_rel M p with he | h
  · exact Subtype.ext he.symm
  rcases lt_trichotomy (code M p) (code M (root M p)) with hl | he | hl
  · exact ((root M p).property ⟨p, flip M h, hl⟩).elim
  · exact Subtype.ext (code_inj M he.symm)
  · exact (p.property ⟨_, h, hl⟩).elim

private theorem root_eq {p q : Pin M} : root M p = root M q ↔ p = q ∨ Matched M p q := by
  constructor
  · intro he
    have hp := root_rel M p
    rw [he] at hp
    rcases hp with hp | hp <;> rcases root_rel M q with hq | hq
    · exact .inl (hp.trans hq.symm)
    · exact .inr (hp.symm ▸ flip M hq)
    · exact .inr (by rw [hq]; exact hp)
    · exact .inl (single M (flip M hp) (flip M hq))
  · rintro (rfl | h)
    · rfl
    rcases root_rel M p with hp | hp
    · have hr : root M (root M p).val = root M p := root_id M _
      rcases root_rel M q with hq | hq
      · apply Subtype.ext
        rw [← hp, ← hq]
        apply code_inj M
        exact le_antisymm (le_of_not_gt (fun hl => (root M p).property
          ⟨q, by rw [← hp]; exact h, by rwa [← hp]⟩))
          (le_of_not_gt (fun hl => (root M q).property
            ⟨p, by rw [← hq]; exact flip M h, by rwa [← hq]⟩))
      · exact Subtype.ext (hp.symm.trans (single M (flip M h) hq))
    · have he := single M h hp
      rw [he, root_id]

private noncomputable abbrev countC := (Lead M).ncard
private noncomputable abbrev countU := (Spare M).ncard
private noncomputable abbrev countB := countC M + countU M
private noncomputable abbrev countD := 4 * (size M * 3 - countC M)

private noncomputable def hub (p : Pin M) : Fin (countC M) :=
  numbered (code_inj M) (Lead M) (root M p)

private theorem hub_eq {p q : Pin M} : hub M p = hub M q ↔ p = q ∨ Matched M p q := by
  rw [hub, hub, Equiv.apply_eq_iff_eq, root_eq]

private theorem hub_used : Function.Surjective (hub M) := by
  intro i
  obtain ⟨p, rfl⟩ := (numbered (code_inj M) (Lead M)).surjective i
  exact ⟨p.val, by rw [hub, root_id]⟩

private noncomputable def owner (i : Fin (countB M)) : Fin (countC M) :=
  Sum.elim id (fun u => hub M (((numbered (code_inj M) (Spare M)).symm u).val))
    (finSumFinEquiv.symm i)

private theorem owned_left (i : Fin (countC M)) :
    owner M (finSumFinEquiv (.inl i)) = i := by simp [owner]

private theorem owned_right (p : Spare M) :
    owner M (finSumFinEquiv (.inr (numbered (code_inj M) (Spare M) p))) = hub M p := by
  simp [owner]

private theorem owner_elim (i : Fin (countB M)) :
    (∃ j : Fin (countC M), i = finSumFinEquiv (.inl j) ∧ owner M i = j) ∨
    (∃ p : Spare M, i = finSumFinEquiv (.inr (numbered (code_inj M) (Spare M) p)) ∧
      owner M i = hub M p) := by
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := countC M) (n := countU M)).surjective i
  rcases j with j | u
  · exact .inl ⟨j, rfl, owned_left _ _⟩
  obtain ⟨p, rfl⟩ := (numbered (code_inj M) (Spare M)).surjective u
  exact .inr ⟨p, rfl, owned_right _ _⟩

private theorem arity (j : Fin (countC M)) :
    Nat.card {p // hub M p = j} + Nat.card {i // owner M i = j} = 3 := by
  obtain ⟨p, rfl⟩ := hub_used M j
  let i : Fin (countB M) := finSumFinEquiv (.inl (hub M p))
  have hi : owner M i = hub M p := owned_left M _
  have hm (q : Pin M) : hub M q = hub M p ↔ q = p ∨ Matched M p q := by
    rw [hub_eq]; exact or_congr Iff.rfl ⟨flip M, flip M⟩
  have hs (q : Spare M) (he : hub M q = hub M p) : q.val = p :=
    ((hub_eq M).mp he).resolve_right fun h => q.property ⟨p, h⟩
  change Nat.card ↥({q | hub M q = hub M p} : Set (Pin M)) +
    Nat.card ↥({u | owner M u = hub M p} : Set (Fin (countB M))) = 3
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  by_cases hp : p ∈ Spare M
  · let k : Fin (countB M) := finSumFinEquiv (.inr (numbered (code_inj M) (Spare M) ⟨p, hp⟩))
    have hk : owner M k = hub M p := owned_right M ⟨p, hp⟩
    have h1 : {q | hub M q = hub M p} = {p} := by
      ext q; exact (hm q).trans (or_iff_left (fun h => hp ⟨q, h⟩))
    have h2 : {u | owner M u = hub M p} = {i, k} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h => ?_, fun h => h.elim (fun hu => hu.symm ▸ hi) (fun hu => hu.symm ▸ hk)⟩
      rcases owner_elim M u with ⟨j, hu, hj⟩ | ⟨q, hu, hq⟩
      · exact .inl (by rw [hu, ← hj, h])
      · have he : q = (⟨p, hp⟩ : Spare M) := Subtype.ext (hs q (hq.symm.trans h))
        exact .inr (by rw [hu, he])
    have hik : i ≠ k := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
    rw [h1, h2, Set.ncard_pair hik, Set.ncard_singleton]
  · obtain ⟨q, hq⟩ := not_not.mp (show ¬¬∃ q, Matched M p q from hp)
    have hne : p ≠ q := fun h => hq.1.ne (congrArg Prod.fst h)
    have h1 : {q | hub M q = hub M p} = {p, q} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hm]
      exact or_congr Iff.rfl ⟨fun h => single M h hq, fun h => h.symm ▸ hq⟩
    have h2 : {u | owner M u = hub M p} = {i} := by
      ext u
      refine ⟨fun h => ?_, fun h => (Set.mem_singleton_iff.mp h).symm ▸ hi⟩
      change owner M u = hub M p at h
      rcases owner_elim M u with ⟨j, hu, hj⟩ | ⟨x, hu, hx⟩
      · rw [Set.mem_singleton_iff, hu, ← hj, h]
      · exact (hp (hs x (hx.symm.trans h) ▸ x.property)).elim
    rw [h1, h2, Set.ncard_pair hne, Set.ncard_singleton]

private noncomputable def circuit : Wiring (net M) (countC M) (countB M) where
  hub := hub M
  owner := owner M
  distinct v := by
    intro i j h
    rcases (hub_eq M).mp h with he | he
    · exact (Prod.mk.inj he).2
    · exact (he.1.ne rfl).elim
  used := hub_used M
  edge v w := by
    constructor
    · intro h
      exact ⟨h.ne, ⟨_, rank_lt M h⟩, ⟨_, rank_lt M h.symm⟩, (hub_eq M).mpr (.inr ⟨h, rfl, rfl⟩)⟩
    · rintro ⟨hne, i, j, he⟩
      exact (((hub_eq M).mp he).resolve_left (fun h => hne (Prod.mk.inj h).1)).1
  unique v w i j k l hne h h' := by
    have h1 := ((hub_eq M).mp h).resolve_left (fun he => hne (Prod.mk.inj he).1)
    have h2 := ((hub_eq M).mp h').resolve_left (fun he => hne (Prod.mk.inj he).1)
    exact Fin.ext (h1.2.1.symm.trans h2.2.1)
  arity := arity M
  capped j := ⟨_, owned_left M j⟩

private noncomputable abbrev total := (size M * 3 + countC M) + (countB M * 5 + countD M * 4)
private abbrev Expanded := Full (Vert M) (countC M) (countB M) (countD M)
private noncomputable abbrev expansion := full (circuit M) (countD M)

private noncomputable def index : Expanded M ≃ Fin (total M) :=
  let old := (Equiv.sumCongr (pin M) (Equiv.refl (Fin (countC M)))).trans finSumFinEquiv
  let extra : (Fin (countB M) × Fin 5) ⊕ (Fin (countD M) × Fin 4) ≃
      Fin (countB M * 5 + countD M * 4) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  (Equiv.sumCongr old extra).trans finSumFinEquiv

private noncomputable def cost :=
  allowance (size M) (countC M) (countB M) (countD M) (quota M.m M.n)

private def edgeAt (x y : ℕ) := ∃ u v : Expanded M, (index M u).val = x ∧
  (index M v).val = y ∧ (expansion M).Adj u v

open Classical in
private noncomputable def edges :=
  (List.range (total M)).flatMap fun x =>
    ((List.range (total M)).filter fun y => decide (x < y ∧ edgeAt M x y)).map fun y => (x, y)

private noncomputable def output : PartitionIntoCliquesInstance := (total M, edges M, cost M)

private theorem mem_edges (x y : ℕ) : (x, y) ∈ edges M ↔ x < total M ∧ y < total M ∧
    x < y ∧ edgeAt M x y := by
  simp [edges, List.mem_flatMap, List.mem_map, List.mem_filter, and_assoc]

private theorem proper : PartitionIntoCliques.WellFormed (output M) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change (edges M).Nodup
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact List.Nodup.map (by intro u v h; exact (Prod.mk.inj h).2) (List.nodup_range.filter _)
    · apply List.Pairwise.imp _ List.nodup_range
      intro x y hxy
      apply List.disjoint_left.mpr
      intro e hx hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, _, he⟩ := List.mem_map.mp hy
      exact hxy (Prod.mk.inj he.symm).1
  · rintro ⟨x, y⟩ he
    obtain ⟨hx, hy, hlt, _⟩ := (mem_edges M x y).mp he
    exact ⟨hx, hy, hlt.ne, fun hr => hlt.asymm ((mem_edges M y x).mp hr).2.2.1⟩
  · change 0 < cost M
    have h : 0 < M.m * (2 * M.n) := Nat.mul_pos M.rows (Nat.mul_pos (by decide) M.vars)
    unfold cost size quota allowance; omega
  · change cost M ≤ total M
    unfold cost allowance total; omega

private noncomputable def graphIso : SimpleGraph.Iso (Graph (output M)) (expansion M) where
  toEquiv := (index M).symm
  map_rel_iff' := by
    intro x y
    change Fin (total M) at x y
    have key (x y : Fin (total M)) : edgeAt M x.val y.val ↔
        (expansion M).Adj ((index M).symm x) ((index M).symm y) := by
      constructor
      · rintro ⟨u, v, h1, h2, h⟩
        rwa [← Fin.ext h1, ← Fin.ext h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · intro h
        exact ⟨_, _, congrArg Fin.val ((index M).apply_symm_apply _),
          congrArg Fin.val ((index M).apply_symm_apply _), h⟩
    change (expansion M).Adj ((index M).symm x) ((index M).symm y) ↔
      (Cslib.Complexity.Karp.edgeGraph (total M) (edges M)).Adj x y
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_edges, mem_edges, key, key]
    constructor
    · intro h
      have hn : x ≠ y := fun he => h.ne (congrArg _ he)
      refine ⟨hn, ?_⟩
      rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun e => hn (Fin.ext e)) with hlt | hlt
      · exact .inl ⟨x.isLt, y.isLt, hlt, h⟩
      · exact .inr ⟨y.isLt, x.isLt, hlt, h.symm⟩
    · rintro ⟨_, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
      · exact h
      · exact h.symm

end Mask

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyDecode)

-- An expression only needs to agree with its machine on inputs in the given context.
-- In particular the inner loops need no assumptions about arbitrary malformed indices.
private abbrev Word := List Bool

private def NumOn {A : Type} (e : A → Word) (f : A → ℕ) : Prop :=
  ∃ g, PolyCount g ∧ ∀ a, g (e a) = f a
private def BitsOn {A : Type} (e : A → Word) (f : A → Word) : Prop :=
  ∃ g : Word → Word, IsPolyTime g ∧ ∀ a, g (e a) = f a
private def TestOn {A : Type} (e : A → Word) (P : A → Prop) : Prop :=
  ∃ g : Word → Bool, IsPolyTime g ∧ ∀ a, g (e a) = true ↔ P a

section
variable {A B : Type} {e : A → Word} {d : B → Word} {r : B → A}
    {m n : A → ℕ} {f g : A → Word} {P Q : A → Prop}

private theorem BitsOn.pull (h : BitsOn e f) (hr : BitsOn d (e ∘ r)) : BitsOn d (f ∘ r) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := hr
  exact ⟨u ∘ v, hv.comp hu, fun b => by simp only [Function.comp_apply, hd, he]⟩

private theorem NumOn.pull (h : NumOn e m) (hr : BitsOn d (e ∘ r)) : NumOn d (m ∘ r) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := hr
  exact ⟨u ∘ v, hv.comp hu, fun b => by simp only [Function.comp_apply, hd, he]⟩

/-- Write a constant unary count on any input by `PolyCount.const`. -/
private theorem NumOn.const (k : ℕ) : NumOn e (fun _ => k) := ⟨_, PolyCount.const k, fun _ => rfl⟩

/-- Lift `PolyCount.add` to a pair of counts on the same input context. -/
private theorem NumOn.add (h : NumOn e m) (k : NumOn e n) : NumOn e (fun a => m a + n a) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := k
  exact ⟨_, hu.add hv, fun a => by rw [he, hd]⟩

/-- Lift `PolyCount.mul` to a pair of counts on the same input context. -/
private theorem NumOn.mul (h : NumOn e m) (k : NumOn e n) : NumOn e (fun a => m a * n a) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := k
  exact ⟨_, hu.mul hv, fun a => by rw [he, hd]⟩

/-- Test two contextual counts for equality using `PolyCount.eq`. -/
private theorem NumOn.eq (h : NumOn e m) (k : NumOn e n) : TestOn e (fun a => m a = n a) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := k
  exact ⟨_, hu.eq hv, fun a => by rw [decide_eq_true_eq, he, hd]⟩

/-- Compare two contextual counts using `PolyCount.le`. -/
private theorem NumOn.le (h : NumOn e m) (k : NumOn e n) : TestOn e (fun a => m a ≤ n a) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := k
  exact ⟨_, hu.le hv, fun a => by rw [decide_eq_true_eq, he, hd]⟩

private theorem NumOn.lt (h : NumOn e m) (k : NumOn e n) : TestOn e (fun a => m a < n a) :=
  (h.add (.const 1)).le k

private theorem TestOn.const (p : Prop) : TestOn e (fun _ => p) := by
  classical
  exact ⟨fun _ => decide p, polyDecode (polyConst _), fun _ => by simp⟩

private theorem TestOn.congr (h : TestOn e P) (h' : ∀ a, P a ↔ Q a) : TestOn e Q :=
  (show P = Q from funext fun a => propext (h' a)) ▸ h

private theorem TestOn.not (h : TestOn e P) : TestOn e (fun a => ¬P a) := by
  obtain ⟨u, hu, he⟩ := h
  exact ⟨_, polyNotB hu, fun a => by simp only [← he, Bool.not_eq_true', Bool.not_eq_true]⟩

private theorem TestOn.and (h : TestOn e P) (k : TestOn e Q) : TestOn e (fun a => P a ∧ Q a) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := k
  have hf : IsPolyTime (fun _ : Word => false) := polyDecode (polyConst _)
  exact ⟨_, polyIteB hu hv hf, fun a => by simp [← he, ← hd]⟩

private theorem TestOn.or (h : TestOn e P) (k : TestOn e Q) : TestOn e (fun a => P a ∨ Q a) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := k
  have ht : IsPolyTime (fun _ : Word => true) := polyDecode (polyConst _)
  refine ⟨_, polyIteB hu ht hv, fun a => ?_⟩
  simp only [← he, ← hd]; split <;> simp_all

/-- Write a fixed word on any input by `polyConst`. -/
private theorem BitsOn.const (w : Word) : BitsOn e (fun _ => w) := ⟨_, polyConst w, fun _ => rfl⟩

private theorem BitsOn.ite (p : TestOn e P) (h : BitsOn e f) (k : BitsOn e g)
    [DecidablePred P] : BitsOn e (fun a => if P a then f a else g a) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := k
  obtain ⟨b, hb, hp⟩ := p
  exact ⟨_, polyIte hb hu hv, fun a => by simp only [hp, he, hd]⟩

/-- Obtain a binary numeral from a contextual unary count by `PolyCount.binary`. -/
private theorem NumOn.binary (h : NumOn e m) : BitsOn e (fun a => bitEncode (m a)) := by
  obtain ⟨u, hu, he⟩ := h
  exact ⟨_, hu.binary, fun a => by rw [he]⟩

/-- Use `polyPack` to concatenate one framed word and one unframed word on a common input. -/
private theorem BitsOn.pack (h : BitsOn e f) (k : BitsOn e g) :
    BitsOn e (fun a => delimit (f a) ++ g a) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := k
  exact ⟨_, polyPack hu hv, fun a => by rw [he, hd]⟩

/-- Read the length of a contextual word in unary by `PolyCount.length`. -/
private theorem BitsOn.length (h : BitsOn e f) : NumOn e (fun a => (f a).length) := by
  obtain ⟨u, hu, he⟩ := h
  exact ⟨_, PolyCount.length hu, fun a => by rw [he]⟩

/-- Drop a contextual number of bits by applying `polyCountIterate` to `polyTail`. -/
private theorem BitsOn.drop (h : BitsOn e f) (hn : NumOn e n) :
    BitsOn e (fun a => (f a).drop (n a)) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hd⟩ := hn
  exact ⟨_, polyCountIterate polyTail (by simp) hv hu, fun a => by rw [List.tail_iterate, he, hd]⟩

private theorem NumOn.sub (h : NumOn e m) (k : NumOn e n) : NumOn e (fun a => m a - n a) := by
  obtain ⟨u, hu, he⟩ := h
  have hh : BitsOn e (fun a => List.replicate (m a) false) := ⟨_, hu, fun a => by rw [he]⟩
  simpa only [List.length_drop, List.length_replicate] using (hh.drop k).length

private theorem BitsOn.headAt (h : BitsOn e f) (hn : NumOn e n) :
    TestOn e (fun a => (f a).getD (n a) false = true) := by
  obtain ⟨u, hu, he⟩ := h.drop hn
  refine ⟨_, polyHead hu, fun a => ?_⟩
  simp only [he, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

-- On a bounded loop the new frame carries a unary index and the old input.
/-- Use `polyFlatMapRange` when only the indices within the loop bound need a correct block. -/
private theorem BitsOn.loop (hn : NumOn e n) (F : A → ℕ → Word)
    (h : ∀ {B : Type} {d : B → Word} (r : B → A), BitsOn d (e ∘ r) →
      ∀ i : B → ℕ, NumOn d i → (∀ b, i b < n (r b)) → BitsOn d (fun b => F (r b) (i b))) :
    BitsOn e (fun a => (List.range (n a)).flatMap (F a)) := by
  obtain ⟨u, hu, he⟩ := hn
  let B := Σ a, Fin (n a)
  let d : B → Word := fun b => delimit (List.replicate b.2.val false) ++ e b.1
  have hp : BitsOn d (e ∘ Sigma.fst) := ⟨_, polyAfterFrame, fun b => by simp [d]⟩
  have hi : NumOn d (fun b => b.2.val) :=
    ⟨_, PolyCount.length polyFirstFrame, fun b => by simp [d]⟩
  obtain ⟨v, hv, hv'⟩ := h Sigma.fst hp _ hi (fun b => b.2.isLt)
  let block (w : Word) (k : ℕ) := v (delimit (List.replicate k false) ++ w)
  have hm : IsPolyTime (fun s => block (afterFrame s) (firstFrame s).length) :=
    (polyPack (show IsPolyTime (fun s => List.replicate (firstFrame s).length false) from
      PolyCount.length polyFirstFrame) polyAfterFrame).comp hv
  refine ⟨_, Cslib.Complexity.PolynomialEncoding.polyFlatMapRange (f := block) hu hm, fun a => ?_⟩
  rw [he]
  exact List.flatMap_congr fun i h => hv' ⟨a, i, List.mem_range.mp h⟩

private theorem NumOn.count (hn : NumOn e n) (p : A → ℕ → Prop)
    (h : ∀ {B : Type} {d : B → Word} (r : B → A), BitsOn d (e ∘ r) →
      ∀ i : B → ℕ, NumOn d i → (∀ b, i b < n (r b)) → TestOn d (fun b => p (r b) (i b))) :
    NumOn e (fun a => {i | i < n a ∧ p a i}.ncard) := by
  classical
  have hm := BitsOn.loop hn (fun a i => if p a i then [false] else [])
    (fun r hr i hi hlt => BitsOn.ite (h r hr i hi hlt) (.const _) (.const _))
  convert hm.length using 1
  funext a
  let b (i : ℕ) := decide (p a i)
  have hs : {i | i < n a ∧ p a i} = (↑((List.range (n a)).filter b).toFinset : Set ℕ) := by
    ext; simp [b]
  rw [hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  generalize List.range (n a) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.length_append, List.filter_cons]
    by_cases h : p a i <;> simp only [b, h, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte, List.length_cons, List.length_nil, zero_add, Nat.add_comm] at ih ⊢ <;> omega

private theorem NumOn.countEquiv {D : A → Type} (hn : NumOn e n)
    (E : ∀ a, D a ≃ Fin (n a)) (s : ∀ a, Set (D a))
    (h : ∀ {B : Type} {d : B → Word} (r : B → A), BitsOn d (e ∘ r) →
      ∀ i : ∀ b, D (r b), NumOn d (fun b => (E _ (i b)).val) → TestOn d (fun b => i b ∈ s (r b))) :
    NumOn e (fun a => (s a).ncard) := by
  let p (a : A) (j : ℕ) := ∃ u ∈ s a, (E a u).val = j
  have hp : NumOn e (fun a => {i | i < n a ∧ p a i}.ncard) := by
    apply NumOn.count hn
    intro B d r hr i hi hlt
    let v (b : B) := (E (r b)).symm ⟨i b, hlt b⟩
    have hv : NumOn d (fun b => (E _ (v b)).val) := by simpa only [v, Equiv.apply_symm_apply]
    apply (h r hr v hv).congr
    intro b
    constructor
    · exact fun hv => ⟨_, hv, by simp [v]⟩
    · rintro ⟨u, hu, he⟩
      have he' : E _ u = ⟨i b, hlt b⟩ := Fin.ext he
      simpa only [v, ← he', Equiv.symm_apply_apply]
  convert hp using 1
  funext a
  apply Set.ncard_congr (fun u _ => (E a u).val)
  · exact fun u hu => ⟨(E a u).isLt, u, hu, rfl⟩
  · exact fun _ _ _ _ he => (E a).injective (Fin.ext he)
  · rintro i ⟨_, u, hu, he⟩
    exact ⟨u, hu, he⟩

private theorem TestOn.existsEquiv {D : A → Type} (hn : NumOn e n)
    (E : ∀ a, D a ≃ Fin (n a)) (p : ∀ a, D a → Prop)
    (h : ∀ {B : Type} {d : B → Word} (r : B → A), BitsOn d (e ∘ r) →
      ∀ i : ∀ b, D (r b), NumOn d (fun b => (E _ (i b)).val) → TestOn d (fun b => p (r b) (i b))) :
    TestOn e (fun a => ∃ i, p a i) := by
  have hc := NumOn.countEquiv hn E (fun a => {i | p a i}) h
  apply ((NumOn.const 0).lt hc).congr
  intro a
  let _ := Fintype.ofEquiv _ (E a).symm
  exact (Set.ncard_pos (s := {i | p a i})).trans Iff.rfl

-- Integer division on unary inputs is another bounded count: count the positive
-- multiples no larger than the dividend, using `Nat.le_div_iff_mul_le`.
private theorem NumOn.div (hm : NumOn e m) (hn : NumOn e n) (hp : ∀ a, 0 < n a) :
    NumOn e (fun a => m a / n a) := by
  have hh := NumOn.count hm (fun a i => (i + 1) * n a ≤ m a) (by
    intro B d r hr i hi _
    exact ((hi.add (.const 1)).mul (hn.pull hr)).le (hm.pull hr))
  convert hh using 1
  funext a
  have he : {i | i < m a ∧ (i + 1) * n a ≤ m a} = (↑(Finset.range (m a / n a)) : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, ← Nat.le_div_iff_mul_le (hp a)]
    have := Nat.div_le_self (m a) (n a)
    omega
  rw [he, Set.ncard_coe_finset, Finset.card_range]

private theorem NumOn.mod (hm : NumOn e m) (hn : NumOn e n) (hp : ∀ a, 0 < n a) :
    NumOn e (fun a => m a % n a) := by
  simpa only [Nat.mod_eq_sub_mul_div] using hm.sub (hn.mul (hm.div hn hp))

private theorem TestOn.table (hm : NumOn e m) (hn : NumOn e n) (l : List (ℕ × ℕ)) :
    TestOn e (fun a => (m a, n a) ∈ l) := by
  induction l with
  | nil => exact (TestOn.const False).congr (by simp)
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    exact (((hm.eq (.const i)).and (hn.eq (.const j))).or ih).congr (by simp)

private theorem TestOn.branch {R : A → Prop} (hp : TestOn e P) (hq : TestOn e Q) (hr : TestOn e R)
    [DecidablePred P] : TestOn e (fun a => if P a then Q a else R a) := by
  apply ((hp.and hq).or (hp.not.and hr)).congr
  intro a; split <;> simp_all

end

private structure Known {A : Type} (e : A → Word) (M : A → Mask) : Prop where
  rows : NumOn e (fun a => (M a).m)
  vars : NumOn e (fun a => (M a).n)
  bits : BitsOn e (fun a => (M a).bits)

section
variable {A B : Type} {e : A → Word} {d : B → Word} {r : B → A} {M : A → Mask}
open Mask

private theorem Known.pull (h : Known e M) (hr : BitsOn d (e ∘ r)) : Known d (M ∘ r) :=
  ⟨h.rows.pull hr, h.vars.pull hr, h.bits.pull hr⟩

private theorem Known.width (h : Known e M) : NumOn e (fun a => 2 * (M a).n) :=
  (NumOn.const 2).mul h.vars

private theorem Known.size (h : Known e M) : NumOn e (fun a => (M a).size) :=
  (h.rows.mul h.width).mul (.const 262)

private theorem Known.pins (h : Known e M) : NumOn e (fun a => (M a).size * 3) :=
  h.size.mul (.const 3)

private abbrev HasNode (e : A → Word) {M : A → Mask} (v : ∀ a, (M a).Vert) :=
  NumOn e (fun a => ((M a).label (v a)).val)
private abbrev HasPin (e : A → Word) {M : A → Mask} (p : ∀ a, (M a).Pin) :=
  NumOn e (fun a => (M a).code (p a))

variable {v w : ∀ a, (M a).Vert} {p q : ∀ a, (M a).Pin}

private theorem number_vertex (h : HasPin e (M := M) p) :
    HasNode e (M := M) (fun a => (p a).1) := by
  have hh := h.div (.const 3) (fun _ => by decide)
  convert hh using 1
  funext a
  exact (congrArg (fun u => u.1.val)
    (finProdFinEquiv.symm_apply_apply ((M a).label (p a).1, (p a).2))).symm

private theorem number_slot (h : HasPin e (M := M) p) : NumOn e (fun a => (p a).2.val) := by
  have hh := h.mod (.const 3) (fun _ => by decide)
  convert hh using 1
  funext a
  exact (congrArg (fun u => u.2.val) ((M a).pin.symm_apply_apply (p a))).symm

private theorem number_site (h : HasNode e (M := M) v) :
    NumOn e (fun a => (finProdFinEquiv (v a).1).val) := by
  have hh := h.div (.const 262) (fun _ => by decide)
  convert hh using 1
  funext a
  exact (congrArg (fun u => u.1.val)
    (finProdFinEquiv.symm_apply_apply (finProdFinEquiv (v a).1, (v a).2))).symm

private theorem number_local (h : HasNode e (M := M) v) : NumOn e (fun a => (v a).2.val) := by
  have hh := h.mod (.const 262) (fun _ => by decide)
  convert hh using 1
  funext a
  exact (congrArg (fun u => u.2.val) ((M a).label.symm_apply_apply (v a))).symm

private theorem number_row (hm : Known e M) (h : HasNode e (M := M) v) :
    NumOn e (fun a => (v a).1.1.val) := by
  have hh := (number_site h).div hm.width (fun a => Nat.mul_pos (by decide) (M a).vars)
  convert hh using 1
  funext a
  exact (congrArg (fun u => u.1.val) (finProdFinEquiv.symm_apply_apply (v a).1)).symm

private theorem number_col (hm : Known e M) (h : HasNode e (M := M) v) :
    NumOn e (fun a => (v a).1.2.val) := by
  have hh := (number_site h).mod hm.width (fun a => Nat.mul_pos (by decide) (M a).vars)
  convert hh using 1
  funext a
  exact (congrArg (fun u => u.2.val) (finProdFinEquiv.symm_apply_apply (v a).1)).symm

private theorem test_mask (hm : Known e M) (hv : HasNode e (M := M) v) :
    TestOn e (fun a => enabled (M a).bits (v a).1) :=
  hm.bits.headAt (((number_row hm hv).mul hm.width).add (number_col hm hv))

private theorem test_cell (hm : Known e M) (hv : HasNode e (M := M) v)
    (hw : HasNode e (M := M) w) :
    TestOn e (fun a => (cell (enabled (M a).bits (v a).1)).Adj (v a).2 (w a).2) := by
  have fixed (f : Bool) := ((number_local hv).eq (number_local hw)).not.and
    ((TestOn.table (number_local hv) (number_local hw) (cellEdges f)).or
      (TestOn.table (number_local hw) (number_local hv) (cellEdges f)))
  apply (TestOn.branch (test_mask hm hv) (fixed true) (fixed false)).congr
  intro a
  cases enabled (M a).bits (v a).1 <;> simp [cell, SimpleGraph.fromRel_adj, Fin.ext_iff]

private theorem test_adj (hm : Known e M) (hv : HasNode e (M := M) v)
    (hw : HasNode e (M := M) w) : TestOn e (fun a => (M a).net.Adj (v a) (w a)) := by
  let rel (a : A) (u t : (M a).Vert) :=
    (u.1 = t.1 ∧ ((cell (enabled (M a).bits u.1)).Adj u.2 t.2 ∨
      (u.1.2.val = 0 ∧ u.2 = 260 ∧ t.2 = 35) ∨
      (u.1.2.val + 1 = 2 * (M a).n ∧ u.2 = 261 ∧ t.2 = 44))) ∨
    (u.1.1.val + 1 = t.1.1.val ∧ u.1.2 = t.1.2 ∧ u.2 = 36 ∧ t.2 = 17) ∨
    (u.1.1 = t.1.1 ∧ u.1.2.val + 1 = t.1.2.val ∧ ((u.2 = 44 ∧ t.2 = 35) ∨
       (u.1.1.val = 0 ∧ u.1.2.val % 2 = 0 ∧ u.2 = 17 ∧ t.2 = 17)))
  have forward {u t : ∀ a, (M a).Vert} (hu : HasNode e (M := M) u)
      (ht : HasNode e (M := M) t) : TestOn e (fun a => rel a (u a) (t a)) := by
    have hx := number_col hm hu
    have hy := number_row hm hu
    have h1 := hx.eq (number_col hm ht)
    have h2 := hy.eq (number_row hm ht)
    have h3 := (hx.add (.const 1)).eq (number_col hm ht)
    have h4 := (hy.add (.const 1)).eq (number_row hm ht)
    have ends (i j : Fin 262) : TestOn e (fun a => (u a).2 = i ∧ (t a).2 = j) := by
      apply (((number_local hu).eq (.const i.val)).and ((number_local ht).eq (.const j.val))).congr
      simp only [Fin.ext_iff, implies_true]
    have hg := ((hx.eq (.const 0)).and (ends 260 35)).or
      (((hx.add (.const 1)).eq hm.width).and (ends 261 44))
    have htop := (hy.eq (.const 0)).and
      (((hx.mod (.const 2) (fun _ => by decide)).eq (.const 0)).and (ends 17 17))
    have hrel := ((h2.and h1).and ((test_cell hm hu ht).or hg)).or
      ((h4.and (h1.and (ends 36 17))).or (h2.and (h3.and ((ends 44 35).or htop))))
    apply hrel.congr
    intro a
    simp only [rel, Prod.ext_iff, Fin.ext_iff]
  apply (TestOn.and (NumOn.eq hv hw).not ((forward hv hw).or (forward hw hv))).congr
  intro a
  rw [net, tiled, SimpleGraph.fromRel_adj]
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]
  rfl

private theorem test_rank (hm : Known e M) (hv : HasNode e (M := M) v)
    (hw : HasNode e (M := M) w) : NumOn e (fun a => (M a).rank (v a) (w a)) := by
  unfold rank beforeKey
  apply NumOn.countEquiv hm.size (fun a => (M a).label)
  intro B d r hr i hi
  exact (test_adj (hm.pull hr) (NumOn.pull hv hr) hi).and (hi.lt (NumOn.pull hw hr))

private theorem test_match (hm : Known e M) (hp : HasPin e (M := M) p)
    (hq : HasPin e (M := M) q) : TestOn e (fun a => (M a).Matched (p a) (q a)) := by
  have h1 := number_vertex hp
  have h2 := number_vertex hq
  exact (test_adj hm h1 h2).and (((test_rank hm h1 h2).eq (number_slot hp)).and
    ((test_rank hm h2 h1).eq (number_slot hq)))

private theorem test_lead (hm : Known e M) (hp : HasPin e (M := M) p) :
    TestOn e (fun a => p a ∈ (M a).Lead) := by
  apply TestOn.not
  apply TestOn.existsEquiv hm.pins (fun a => (M a).pin)
  intro B d r hr q hq
  exact (test_match (hm.pull hr) (NumOn.pull hp hr) hq).and (hq.lt (NumOn.pull hp hr))

private theorem test_spare (hm : Known e M) (hp : HasPin e (M := M) p) :
    TestOn e (fun a => p a ∈ (M a).Spare) := by
  apply TestOn.not
  apply TestOn.existsEquiv hm.pins (fun a => (M a).pin)
  intro B d r hr q hq
  exact test_match (hm.pull hr) (NumOn.pull hp hr) hq

private theorem Known.centers (hm : Known e M) : NumOn e (fun a => (M a).countC) := by
  apply NumOn.countEquiv hm.pins (fun a => (M a).pin) (fun a => (M a).Lead)
  intro B d r hr p hp
  exact test_lead (hm.pull hr) hp

private theorem Known.unused (hm : Known e M) : NumOn e (fun a => (M a).countU) := by
  apply NumOn.countEquiv hm.pins (fun a => (M a).pin) (fun a => (M a).Spare)
  intro B d r hr p hp
  exact test_spare (hm.pull hr) hp

private theorem Known.caps (hm : Known e M) : NumOn e (fun a => (M a).countB) :=
  hm.centers.add hm.unused

private theorem Known.fours (hm : Known e M) : NumOn e (fun a => (M a).countD) :=
  (NumOn.const 4).mul (hm.pins.sub hm.centers)

private theorem Known.total (hm : Known e M) : NumOn e (fun a => (M a).total) :=
  (hm.pins.add hm.centers).add ((hm.caps.mul (.const 5)).add (hm.fours.mul (.const 4)))

private theorem Known.cost (hm : Known e M) : NumOn e (fun a => (M a).cost) :=
  ((hm.centers.add ((NumOn.const 2).mul hm.caps)).add hm.fours).add
    (hm.size.sub ((hm.rows.mul hm.width).mul (.const 126)))

private theorem number_lead (hm : Known e M) (hp : HasPin e (M := M) p) :
    NumOn e (fun a => beforeKey (M a).code (M a).Lead (p a)) := by
  unfold beforeKey
  apply NumOn.countEquiv hm.pins (fun a => (M a).pin)
  intro B d r hr q hq
  exact (test_lead (hm.pull hr) hq).and (hq.lt (NumOn.pull hp hr))

private theorem number_spare (hm : Known e M) (hp : HasPin e (M := M) p) :
    NumOn e (fun a => beforeKey (M a).code (M a).Spare (p a)) := by
  unfold beforeKey
  apply NumOn.countEquiv hm.pins (fun a => (M a).pin)
  intro B d r hr q hq
  exact (test_spare (hm.pull hr) hq).and (hq.lt (NumOn.pull hp hr))

private theorem test_hub (hm : Known e M) (hp : HasPin e (M := M) p)
    {j : A → ℕ} (hj : NumOn e j) : TestOn e (fun a => ((M a).hub (p a)).val = j a) := by
  let P (a : A) (q : (M a).Pin) := q ∈ (M a).Lead ∧
    ((M a).code (p a) = (M a).code q ∨ (M a).Matched (p a) q) ∧
    beforeKey (M a).code (M a).Lead q = j a
  have ht : TestOn e (fun a => ∃ q, P a q) := by
    apply TestOn.existsEquiv hm.pins (fun a => (M a).pin)
    intro B d r hr q hq
    have m := hm.pull hr
    have h := NumOn.pull hp hr
    exact (test_lead m hq).and (((h.eq hq).or (test_match m h hq)).and
      ((number_lead m hq).eq (hj.pull hr)))
  apply ht.congr
  intro a
  constructor
  · rintro ⟨q, hq, h | h, hr⟩
    · have he := (M a).code_inj h
      rw [he, Mask.hub, show (M a).root q = ⟨q, hq⟩ from (M a).root_id ⟨q, hq⟩]
      exact hr
    · rw [((M a).hub_eq).mpr (.inr h), Mask.hub,
        show (M a).root q = ⟨q, hq⟩ from (M a).root_id ⟨q, hq⟩]
      exact hr
  · intro h
    exact ⟨_, ((M a).root (p a)).property, ((M a).root_rel (p a)).imp_left
      (congrArg (M a).code), h⟩

private theorem test_owner (hm : Known e M) {i : ∀ a, Fin (M a).countB}
    (hi : NumOn e (fun a => (i a).val)) {j : A → ℕ} (hj : NumOn e j) :
    TestOn e (fun a => ((M a).owner (i a)).val = j a) := by
  let P (a : A) (p : (M a).Pin) := p ∈ (M a).Spare ∧
    (i a).val = (M a).countC + beforeKey (M a).code (M a).Spare p ∧
    ((M a).hub p).val = j a
  have ht : TestOn e (fun a => ∃ p, P a p) := by
    apply TestOn.existsEquiv hm.pins (fun a => (M a).pin)
    intro B d r hr p hp
    have m := hm.pull hr
    exact (test_spare m hp).and (((hi.pull hr).eq (m.centers.add (number_spare m hp))).and
      (test_hub m hp (hj.pull hr)))
  apply (((hi.lt hm.centers).and (hi.eq hj)).or ht).congr
  intro a
  constructor
  · rintro (⟨h, he⟩ | ⟨p, hp, he, hj'⟩)
    · let z : Fin (M a).countC := ⟨_, h⟩
      have hz : i a = finSumFinEquiv (.inl z) := Fin.ext rfl
      rw [hz, Mask.owned_left]; exact he
    · let z : (M a).Spare := ⟨p, hp⟩
      have hz : i a = finSumFinEquiv (.inr (numbered (M a).code_inj (M a).Spare z)) := by
        apply Fin.ext
        rw [finSumFinEquiv_apply_right, Fin.val_natAdd]
        exact he
      rw [hz, Mask.owned_right]; exact hj'
  · intro h
    rcases (M a).owner_elim (i a) with ⟨z, hz, he⟩ | ⟨p, hp, he⟩
    · rw [he] at h
      exact .inl (by rw [hz]; exact ⟨z.isLt, h⟩)
    · rw [he] at h
      refine .inr ⟨p, p.property, ?_, h⟩
      rw [hp, finSumFinEquiv_apply_right, Fin.val_natAdd]; rfl

end

namespace Mask

variable (M : Mask)

private abbrev shift (j : ℕ) := size M * 3 + j
private noncomputable abbrev capNum (i : Fin (countB M)) (j : Fin 5) :=
  (size M * 3 + countC M) + (j.val + 5 * i.val)
private noncomputable abbrev fourNum (i : Fin (countD M)) (j : Fin 4) :=
  (size M * 3 + countC M) + (countB M * 5 + (j.val + 4 * i.val))

-- Each alternative describes one kind of edge in the numbered graph. The reverse
-- orientation is tested separately, before the final increasing-pair filter.
private def template (x y : ℕ) :=
  (∃ p q : Pin M, code M p = x ∧ code M q = y ∧ p.1 = q.1) ∨
  (∃ p : Pin M, code M p = x ∧ shift M (hub M p).val = y) ∨
  (∃ i : Fin (countB M), shift M (owner M i).val = x ∧ capNum M i 0 = y) ∨
  (∃ (i : Fin (countB M)) (u v : Fin 5), capNum M i u = x ∧ capNum M i v = y ∧ cap.Adj u v) ∨
  (∃ (i : Fin (countD M)) (u v : Fin 4), fourNum M i u = x ∧ fourNum M i v = y)

private theorem template_adj {x y : ℕ} (hne : x ≠ y) (h : template M x y) : edgeAt M x y := by
  have mk (u v : Expanded M) (hu : (index M u).val = x) (hv : (index M v).val = y)
      (he : u ≠ v → (expansion M).Adj u v) : edgeAt M x y := by
    refine ⟨u, v, hu, hv, he ?_⟩
    rintro rfl; exact hne (hu.symm.trans hv)
  rcases h with ⟨p, q, h1, h2, he⟩ | ⟨p, h1, h2⟩ | ⟨i, h1, h2⟩ |
      ⟨i, u, v, h1, h2, he⟩ | ⟨i, u, v, h1, h2⟩
  · apply mk (.inl (.inl p)) (.inl (.inl q)) h1 h2
    intro hn
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hn, .inl ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun h => hn (congrArg _ h), .inl he⟩)⟩
  · apply mk (.inl (.inl p)) (.inl (.inr (hub M p))) h1 h2
    intro hn
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hn, .inl ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨by simp, .inl rfl⟩)⟩
  · apply mk (.inl (.inr (owner M i))) (.inr (.inl (i, 0))) h1 h2
    exact fun hn => (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hn, .inl ⟨rfl, rfl⟩⟩
  · apply mk (.inr (.inl (i, u))) (.inr (.inl (i, v))) h1 h2
    exact fun hn => (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hn, .inl ⟨rfl, he⟩⟩
  · apply mk (.inr (.inr (i, u))) (.inr (.inr (i, v))) h1 h2
    exact fun hn => (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hn, .inl rfl⟩

set_option maxHeartbeats 900000 in -- Inspect the sixteen combinations of endpoint types.
private theorem template_iff (x y : ℕ) : edgeAt M x y ↔
    x ≠ y ∧ (template M x y ∨ template M y x) := by
  constructor
  · rintro ⟨u, v, rfl, rfl, h⟩
    refine ⟨fun he => h.ne ((index M).injective (Fin.ext he)), ?_⟩
    rcases u with (p | j) | (⟨i, a⟩ | ⟨i, a⟩) <;>
      rcases v with (q | l) | (⟨k, b⟩ | ⟨k, b⟩) <;>
      simp only [expansion, full, core, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, not_false_eq_true, or_false, true_and, false_or, or_self,
        and_false, Prod.mk.injEq, not_and] at h
    · exact .inl (.inl ⟨p, q, rfl, rfl, by grind⟩)
    · subst l; exact .inl (.inr (.inl ⟨p, rfl, rfl⟩))
    · subst j; exact .inr (.inr (.inl ⟨q, rfl, rfl⟩))
    · obtain ⟨rfl, rfl⟩ := h; exact .inl (.inr (.inr (.inl ⟨k, rfl, rfl⟩)))
    · obtain ⟨rfl, rfl⟩ := h; exact .inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩)))
    · have he : i = k := by grind
      subst k
      exact .inl (.inr (.inr (.inr (.inl ⟨i, a, b, rfl, rfl, by grind [SimpleGraph.Adj.symm]⟩))))
    · have he : i = k := by grind
      subst k
      exact .inl (.inr (.inr (.inr (.inr ⟨i, a, b, rfl, rfl⟩))))
  · rintro ⟨hne, h | h⟩
    · exact template_adj M hne h
    obtain ⟨u, v, hu, hv, he⟩ := template_adj M hne.symm h
    exact ⟨v, u, hv, hu, he.symm⟩
end Mask

section
variable {A : Type} {e : A → Word} {M : A → Mask} {x y : A → ℕ}
open Mask

private theorem TestOn.fixed {D : Type} [Finite D] {p : A → D → Prop}
    (h : ∀ i, TestOn e (fun a => p a i)) : TestOn e (fun a => ∃ i, p a i) := by
  classical
  let _ := Fintype.ofFinite D
  have hh (s : Finset D) : TestOn e (fun a => ∃ i ∈ s, p a i) := by
    induction s using Finset.induction_on with
    | empty => exact (TestOn.const False).congr (by simp)
    | @insert i s _ ih =>
      apply ((h i).or ih).congr
      intro a; simp
  simpa using hh Finset.univ

private theorem TestOn.byIndex {n : A → ℕ} (hn : NumOn e n) (p : ∀ a, Fin (n a) → Prop)
    (h : ∀ {B : Type} {d : B → Word} (r : B → A), BitsOn d (e ∘ r) →
      ∀ i : ∀ b, Fin (n (r b)), NumOn d (fun b => (i b).val) → TestOn d (fun b => p (r b) (i b))) :
    TestOn e (fun a => ∃ i, p a i) := TestOn.existsEquiv hn (fun _ => Equiv.refl _) p h

set_option maxHeartbeats 850000 in -- Elaborate the five edge types and nested finite searches.
private theorem test_template (hm : Known e M) (hx : NumOn e x) (hy : NumOn e y) :
    TestOn e (fun a => (M a).template (x a) (y a)) := by
  unfold template
  refine TestOn.or ?_ (TestOn.or ?_ (TestOn.or ?_ (TestOn.or ?_ ?_)))
  · apply TestOn.existsEquiv hm.pins (fun a => (M a).pin)
    intro B d r hr p hp
    apply TestOn.existsEquiv (hm.pull hr).pins (fun b => (M (r b)).pin)
    intro C f s hs q hq
    have h := (hp.pull hs).eq ((hx.pull hr).pull hs)
    have h' := hq.eq ((hy.pull hr).pull hs)
    have hv := number_vertex (M := fun a => M (r (s a))) (p := fun a => p (s a)) (hp.pull hs)
    have hw := number_vertex (M := M ∘ r ∘ s) (p := q) hq
    refine h.and (h'.and ((NumOn.eq hv hw).congr ?_))
    intro i; simp only [Fin.val_inj, Equiv.apply_eq_iff_eq, Function.comp_apply]
  · apply TestOn.existsEquiv hm.pins (fun a => (M a).pin)
    intro B d r hr p hp
    have h := hm.pull hr
    have hy' := hy.pull hr
    apply (hp.eq (hx.pull hr)).and
    apply ((h.pins.le hy').and (test_hub h hp (hy'.sub h.pins))).congr
    intro a; simp only [Function.comp_apply, shift]; omega
  · apply TestOn.byIndex hm.caps
    intro B d r hr i hi
    have h := hm.pull hr
    have hx' := hx.pull hr
    have hc := (h.pins.add h.centers).add ((NumOn.const 0).add ((NumOn.const 5).mul hi))
    refine TestOn.and ?_ (hc.eq (hy.pull hr))
    apply ((h.pins.le hx').and (test_owner h hi (hx'.sub h.pins))).congr
    intro a; simp only [Function.comp_apply, shift]; omega
  · apply TestOn.byIndex hm.caps
    intro B d r hr i hi
    have h := hm.pull hr
    have hcap (u : Fin 5) := (h.pins.add h.centers).add
      ((NumOn.const u.val).add ((NumOn.const 5).mul hi))
    apply TestOn.fixed
    intro u
    apply TestOn.fixed
    intro v
    exact ((hcap u).eq (hx.pull hr)).and (((hcap v).eq (hy.pull hr)).and (.const (cap.Adj u v)))
  · apply TestOn.byIndex hm.fours
    intro B d r hr i hi
    have h := hm.pull hr
    have he (u : Fin 4) := (h.pins.add h.centers).add
      ((h.caps.mul (.const 5)).add ((NumOn.const u.val).add ((NumOn.const 4).mul hi)))
    apply TestOn.fixed
    intro u
    apply TestOn.fixed
    intro v
    exact ((he u).eq (hx.pull hr)).and ((he v).eq (hy.pull hr))

private theorem test_edge (hm : Known e M) (hx : NumOn e x) (hy : NumOn e y) :
    TestOn e (fun a => (M a).edgeAt (x a) (y a)) := by
  refine ((hx.eq hy).not.and ((test_template hm hx hy).or (test_template hm hy hx))).congr ?_
  exact fun a => ((M a).template_iff _ _).symm

private theorem write_edges (hm : Known e M) : BitsOn e (fun a => bitEncode ((M a).edges)) := by
  classical
  let block (a : A) (x y : ℕ) := if x < y ∧ (M a).edgeAt x y then delimit (bitEncode (x, y)) else []
  let row (a : A) (x : ℕ) := (List.range (M a).total).flatMap (block a x)
  have hw : BitsOn e (fun a => (List.range (M a).total).flatMap (row a)) := by
    apply BitsOn.loop hm.total
    intro B d r hr x hx _
    apply BitsOn.loop (hm.pull hr).total (fun b => block (r b) (x b))
    intro C f s hs y hy _
    have h := hx.pull hs
    have ha := (hm.pull hr).pull hs
    have hb := test_edge ha h hy
    have he := h.binary.pack hy.binary
    have hp := he.pack (.const [])
    simp only [List.append_nil] at hp
    exact BitsOn.ite ((h.lt hy).and hb) hp (.const [])
  convert hw using 1
  funext a
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, edges, List.flatMap_assoc]
  apply List.flatMap_congr
  intro x _
  unfold row
  generalize List.range (M a).total = l
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases h : x < y ∧ (M a).edgeAt x y
    · simp only [List.filter_cons, decide_eq_true_eq, h, and_self, ↓reduceIte, List.map_cons,
        List.flatMap_cons, block] at ih ⊢
      rw [ih]
    · simp only [List.filter_cons, decide_eq_true_eq, h, ↓reduceIte, List.flatMap_cons,
        block, List.nil_append] at ih ⊢
      exact ih

private theorem write_output (hm : Known e M) : BitsOn e (fun a => bitEncode ((M a).output)) :=
  hm.total.binary.pack ((write_edges hm).pack hm.cost.binary)

private def prefixScan (on bit : Bool) : Bool × Word :=
  (on && bit, if on && bit then [false] else [])

private theorem read_prefix (k : A → ℕ) (tail : A → Word)
    (h : BitsOn e (fun a => List.replicate (k a) true ++ false :: tail a)) : NumOn e k := by
  obtain ⟨g, hg, he⟩ := h
  let run := scan prefixScan (fun _ => [])
  have off (w : Word) : run false w = [] := by
    induction w with
    | nil => rfl
    | cons b w ih => exact ih
  have out (n : ℕ) (w : Word) : run true (List.replicate n true ++ false :: w) =
      List.replicate n false := by
    induction n with
    | zero => exact off w
    | succ n ih => rw [List.replicate_succ, List.replicate_succ]; exact congrArg (false :: ·) ih
  have hp : IsPolyTime (run true ∘ g) := hg.comp (polyScan _ _ _)
  exact ⟨_, PolyCount.length hp, fun a => by
    simp only [Function.comp_apply, he, out, List.length_replicate]⟩

private def header (M : Mask) := List.replicate M.n true ++ false ::
  (List.replicate M.m true ++ false :: M.bits)

private theorem known_header : Known header id := by
  have raw : BitsOn header header := ⟨id, polyDecode polyEncode, fun _ => rfl⟩
  have hn := read_prefix Mask.n (fun m => List.replicate m.m true ++ false :: m.bits) raw
  have ha : BitsOn header (fun m => List.replicate m.m true ++ false :: m.bits) := by
    simpa [header, List.drop_append] using raw.drop (hn.add (.const 1))
  have hm := read_prefix Mask.m Mask.bits ha
  refine ⟨hm, hn, ?_⟩
  simpa [List.drop_append] using ha.drop (hm.add (.const 1))

/-- The empty padded input emits the one-block instance. For positive dimensions,
the output on a unary header and its mask encodes a well-formed ordinary instance
isomorphic to the expansion, with the corresponding clique budget. -/
public theorem exists_emitter : ∃ emit : List Bool → List Bool, IsPolyTime emit ∧
    emit [] = bitEncode yes ∧ ∀ (m n : ℕ) (bits : List Bool), 0 < m → 0 < n →
      ∃ (i : PartitionIntoCliquesInstance) (c b d : ℕ) (a : Wiring (tiled m n bits) c b),
        emit (List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)) =
          bitEncode i ∧ PartitionIntoCliques.WellFormed i ∧
        Nonempty (SimpleGraph.Iso (Graph i) (full a d)) ∧
        i.2.2 = allowance (Fintype.card (Node m n)) c b d (quota m n) := by
  obtain ⟨g, hg, hspec⟩ := write_output known_header
  refine ⟨_, polyIte polyIsEmpty (polyConst (bitEncode yes)) hg, rfl, ?_⟩
  intro m n bits hm hn
  let M : Mask := ⟨m, n, bits, hm, hn⟩
  refine ⟨M.output, M.countC, M.countB, M.countD, M.circuit, ?_, M.proper, ⟨M.graphIso⟩, ?_⟩
  · have h : (header M).isEmpty = false := by simp [header]
    change (if (header M).isEmpty then bitEncode yes else g (header M)) = bitEncode M.output
    rw [h]; exact hspec M
  · simp only [Node, Site, Fintype.card_prod, Fintype.card_fin]
    rfl
end

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness
