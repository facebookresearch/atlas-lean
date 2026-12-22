/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueWidthDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Combinatorics.SimpleGraph.RankWidthCliqueWidth
import MathlibExt.Computability.TuringMachine.Composition

/-!
# CLIQUE-WIDTH belongs to NP

The certificate records only the binary branching of an expression. Each row lists vertex-label
pairs for a nonempty induced subgraph. It either has one vertex or combines two other rows on
nonempty disjoint vertex sets. There is no need to check the order of the rows: the sets strictly
shrink when following a split. To combine two rows, each required cross-edge must belong to a
complete pair of distinct label classes **in the whole union**. Joining these classes therefore
adds no unwanted edges, even within a child. The parent labels may then coarsen the classes.

`compress` proves that such rows suffice: traversing an expression backwards, a missing edge
must still be addable by a complete join, and relabelling cannot separate equal labels. Unary
operations thus cost no rows. The vertex count is binary, so even one row per vertex could be
exponential. We retain only edge endpoints and vertex zero; `check_sound` adds the remaining
isolates back by disjoint union, without needing another label.

`check_tests` implements bounded quantification by polynomial-time loops over framed bit strings.
`verifier` also checks decodability of both arguments. `short_bits` bounds the certificate by
`160 (|x| + 1)³` bits, using the lengths of the actual input fields, not a canonical re-encoding.
-/

@[expose] public section

open SimpleGraph

namespace MetaMathlibExt.Complexity.NPComplete.CliqueWidth

/-! ### Local checks on the rows -/

local notation "Row" => List (ℕ × ℕ)

private def HasKey (r : Row) (x : ℕ) := ∃ a ∈ r, a.1 = x

private def Valid (i : CliqueWidthInstance) (r : Row) :=
  (∃ a ∈ r, a.1 < i.1) ∧ ∀ a ∈ r, a.1 < i.1 ∧ a.2 < i.2.2

-- Test joins on the listed endpoints. `fromRel` symmetrises the list and drops loops.
private def Merge (E r p q : Row) :=
  let G := fromRel fun x y : ℕ => ∃ e ∈ E, e = (x, y)
  (∀ a ∈ p, ∀ b ∈ q, a.1 ≠ b.1) ∧
  (∀ a ∈ p ++ q, HasKey r a.1) ∧ (∀ a ∈ r, HasKey (p ++ q) a.1) ∧
  (∀ a ∈ p ++ q, ∀ b ∈ p ++ q, a.2 = b.2 →
    ∀ x ∈ r, ∀ y ∈ r, x.1 = a.1 → y.1 = b.1 → x.2 = y.2) ∧
  (∀ a ∈ p, ∀ b ∈ q, G.Adj a.1 b.1 → a.2 ≠ b.2 ∧
    ∀ x ∈ p ++ q, ∀ y ∈ p ++ q, x.2 = a.2 → y.2 = b.2 → G.Adj x.1 y.1)

private def Step (i : CliqueWidthInstance) (c : List Row) (r : Row) :=
  Valid i r ∧ ((∀ a ∈ r, ∀ b ∈ r, a.1 = b.1) ∨ ∃ p ∈ c, ∃ q ∈ c, Merge i.2.1 r p q)

private def Check (i : CliqueWidthInstance) (c : List Row) :=
  WellFormed i ∧ (∀ r ∈ c, Step i c r) ∧
  ∃ r ∈ c, ∀ e ∈ i.2.1, HasKey r e.1 ∧ HasKey r e.2

/-! ### Soundness: construct a labelled induced subgraph for each row -/

/-- Choose one listed label per key. Repeated entries need not be rejected by the verifier. -/
private def Covers {i : CliqueWidthInstance} {V : Type} (r : Row) (f : V → Fin i.1)
    (l : V → Fin i.2.2) :=
  (∀ v, ((f v).val, (l v).val) ∈ r) ∧ ∀ a ∈ r, ∃ v, (f v).val = a.1

private def Realizes (i : CliqueWidthInstance) (r : Row) :=
  ∃ (V : Type) (f : V → Fin i.1) (l : V → Fin i.2.2), Function.Injective f ∧
    Covers (i := i) r f l ∧ CWExpressible i.2.2 V ((Graph i).comap f) l

private theorem realize_merge {i : CliqueWidthInstance} {r p q : Row} (hv : Valid i r)
    (hm : Merge i.2.1 r p q) (hp : Realizes i p) (hq : Realizes i q) : Realizes i r := by
  classical
  obtain ⟨V, f, l, hf, ⟨hl, hfp⟩, hp⟩ := hp
  obtain ⟨W, g, m, hg, ⟨hm', hgq⟩, hq⟩ := hq
  obtain ⟨hd, hsub, hsup, hc, hj⟩ := hm
  let u := Sum.elim f g
  let t := Sum.elim l m
  have hu : Function.Injective u := by
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl (hf e)
    · exact (hd _ (hl x) _ (hm' y) (congrArg Fin.val e)).elim
    · exact (hd _ (hl y) _ (hm' x) (congrArg Fin.val e.symm)).elim
    · exact congrArg Sum.inr (hg e)
  have ht (x) : ((u x).val, (t x).val) ∈ p ++ q := by
    cases x with
    | inl x => exact List.mem_append_left _ (hl x)
    | inr x => exact List.mem_append_right _ (hm' x)
  have hr (x) : ∃ z : Fin i.2.2, ((u x).val, z.val) ∈ r := by
    obtain ⟨⟨a, b⟩, hab, he⟩ := hsub _ (ht x)
    exact ⟨⟨b, (hv.2 _ hab).2⟩, by simpa only [← show a = (u x).val from he] using hab⟩
  choose s hs using hr
  refine ⟨V ⊕ W, u, s, hu, ⟨hs, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨b, hb, e⟩ := hsup a ha
    rcases List.mem_append.mp hb with h | h
    · obtain ⟨x, hx⟩ := hfp _ h
      exact ⟨.inl x, hx.trans e⟩
    · obtain ⟨x, hx⟩ := hgq _ h
      exact ⟨.inr x, hx.trans e⟩
  · let T := (Graph i).comap u
    let pairs := Finset.univ.filter fun ab : Fin i.2.2 × Fin i.2.2 =>
      ab.1 ≠ ab.2 ∧ ∀ x y, t x = ab.1 → t y = ab.2 → T.Adj x y
    have cross (x : V) (y : W) (e : T.Adj (.inl x) (.inr y)) : (l x, m y) ∈ pairs := by
      obtain ⟨hne, h⟩ := hj _ (hl x) _ (hm' y) (by
        simpa [T, u, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, Fin.ext_iff] using e)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hne (congrArg Fin.val he), ?_⟩
      intro a b ea eb
      simpa [T, Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, Fin.ext_iff] using
        h _ (ht a) _ (ht b) (congrArg Fin.val ea) (congrArg Fin.val eb)
    have joined := HasRankWidthAtMost.join_pairs (CWExpressible.union hp hq) pairs
      (fun _ h => (Finset.mem_filter.mp h).2.1)
    have he : ((Graph i).comap f ⊕g (Graph i).comap g) ⊔
        fromRel (fun x y => (t x, t y) ∈ pairs) = T := by
      ext x y
      rw [sup_adj, fromRel_adj]
      constructor
      · rintro (h | ⟨_, h | h⟩)
        · cases x <;> cases y <;> first | exact h | simp at h
        · exact (Finset.mem_filter.mp h).2.2 _ _ rfl rfl
        · exact ((Finset.mem_filter.mp h).2.2 _ _ rfl rfl).symm
      · intro h
        cases x with
        | inl x =>
          cases y with
          | inl y => exact .inl h
          | inr y => exact .inr ⟨h.ne, .inl (cross x y h)⟩
        | inr x =>
          cases y with
          | inl y => exact .inr ⟨h.ne, .inr (cross y x h.symm)⟩
          | inr y => exact .inl h
    rw [he] at joined
    exact HasRankWidthAtMost.coarsen joined fun x y e => Fin.ext
      (hc _ (ht x) _ (ht y) (congrArg Fin.val e) _ (hs x) _ (hs y) rfl rfl)

private def keys (r : Row) := (r.map Prod.fst).toFinset

private theorem key_iff {r : Row} {x : ℕ} : x ∈ keys r ↔ HasKey r x := by
  simp [keys, HasKey]

private theorem realize {i : CliqueWidthInstance} {c : List Row} (hc : ∀ r ∈ c, Step i c r)
    (r : Row) (hr : r ∈ c) : Realizes i r := by
  generalize he : keys r = s
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    subst s
    obtain ⟨hv, h | ⟨p, hp, q, hq, hm⟩⟩ := hc r hr
    · obtain ⟨a, ha, hn⟩ := hv.1
      let f : Unit → Fin i.1 := fun _ => ⟨a.1, hn⟩
      refine ⟨Unit, f, fun _ => ⟨a.2, (hv.2 a ha).2⟩, Function.injective_of_subsingleton _,
        ⟨fun _ => ha, fun b hb => ⟨(), h a ha b hb⟩⟩, ?_⟩
      rw [show (Graph i).comap f = ⊥ by ext x y; simp [f]]
      exact .vertex _ _
    · obtain ⟨a, ha, _⟩ := (hc p hp).1.1
      obtain ⟨b, hb, _⟩ := (hc q hq).1.1
      have sub : keys (p ++ q) ⊆ keys r := by
        intro x hx
        obtain ⟨z, hz, rfl⟩ := key_iff.mp hx
        exact key_iff.mpr (hm.2.1 z hz)
      rw [show keys (p ++ q) = keys p ∪ keys q by simp [keys]] at sub
      obtain ⟨subp, subq⟩ := Finset.union_subset_iff.mp sub
      refine realize_merge hv hm (ih _ ⟨subp, ?_⟩ p hp rfl) (ih _ ⟨subq, ?_⟩ q hq rfl)
      · intro he
        obtain ⟨z, hz, ez⟩ := key_iff.mp (he (subq (key_iff.mpr ⟨b, hb, rfl⟩)))
        exact hm.1 z hz b hb ez
      · intro he
        obtain ⟨z, hz, ez⟩ := key_iff.mp (he (subp (key_iff.mpr ⟨a, ha, rfl⟩)))
        exact hm.1 a ha z hz ez.symm

private theorem generated_of_cw {k : ℕ} {V : Type} {G : SimpleGraph V} {l : V → Fin k}
    (h : CWExpressible k V G l) :
    ∃ (W : Type) (H : SimpleGraph W) (m : W → Fin k), Generated k W H m ∧
      ∃ e : V ≃ W, (∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) ∧ ∀ x, l x = m (e x) := by
  induction h with
  | vertex V i =>
    exact ⟨_, _, _, .vertex i, Equiv.ofUnique V Unit, fun _ _ => Iff.rfl, fun _ => rfl⟩
  | union _ _ ih ih' =>
    obtain ⟨_, _, _, hg, e, he, hl⟩ := ih
    obtain ⟨_, _, _, hh, d, hd, hm⟩ := ih'
    refine ⟨_, _, _, .union hg hh, Equiv.sumCongr e d, ?_, ?_⟩
    · rintro (x | x) (y | y) <;> simp [he, hd]
    · rintro (x | x) <;> simp [hl, hm]
  | join i j hij _ ih =>
    obtain ⟨_, _, _, hg, e, he, hl⟩ := ih
    refine ⟨_, _, _, .join i j hij hg, e, ?_, hl⟩
    intro x y
    simp [fromRel_adj, he, hl]
  | relabel i j _ ih =>
    obtain ⟨_, _, _, hg, e, he, hl⟩ := ih
    exact ⟨_, _, _, .relabel i j hg, e, he, fun x => by simp [hl]⟩
  | iso d _ ih =>
    obtain ⟨_, _, _, hg, e, he, hl⟩ := ih
    refine ⟨_, _, _, hg, d.symm.trans e, ?_, fun x => hl _⟩
    intro x y
    rw [← comap_symm]
    exact he (d.symm x) (d.symm y)

private theorem check_sound {i : CliqueWidthInstance} {c : List Row} (h : Check i c) :
    WellFormed i ∧ CliqueWidthFeasible i := by
  classical
  obtain ⟨hw, hc, r, hr, he⟩ := h
  obtain ⟨V, f, l, hf, hcov, hcw⟩ := realize hc r hr
  obtain ⟨a, ha, _⟩ := (hc _ hr).1.1
  let color : Fin i.2.2 := ⟨a.2, ((hc _ hr).1.2 _ ha).2⟩
  have covers (v w : Fin i.1) (hadj : (Graph i).Adj v w) : v ∈ Set.range f := by
    have hv : HasKey r v.val := by
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] at hadj
      rcases hadj.2 with e | e
      · exact (he _ e).1
      · exact (he _ e).2
    obtain ⟨p, hp, ep⟩ := hv
    obtain ⟨x, hx⟩ := hcov.2 p hp
    exact ⟨x, Fin.ext (hx.trans ep)⟩
  have extend (s : Finset (Fin i.1)) :
      ∃ (W : Type) (g : W → Fin i.1) (m : W → Fin i.2.2), Function.Injective g ∧
        Set.range f ⊆ Set.range g ∧ (∀ v ∈ s, v ∈ Set.range g) ∧
        CWExpressible i.2.2 W ((Graph i).comap g) m := by
    induction s using Finset.induction_on with
    | empty => exact ⟨V, f, l, hf, Set.Subset.rfl, by simp, hcw⟩
    | insert v s _ ih =>
      obtain ⟨W, g, m, hg, hs, ht, hG⟩ := ih
      by_cases hv : v ∈ Set.range g
      · exact ⟨W, g, m, hg, hs, by simpa using And.intro hv ht, hG⟩
      let u := Sum.elim g (fun _ : Unit => v)
      have inc : Set.range g ⊆ Set.range u := by
        rintro _ ⟨x, rfl⟩
        exact ⟨.inl x, rfl⟩
      refine ⟨_, u, Sum.elim m (fun _ => color), ?_, hs.trans inc, ?_, ?_⟩
      · rintro (x | x) (y | y) e
        · exact congrArg Sum.inl (hg e)
        · exact (hv ⟨x, e⟩).elim
        · exact (hv ⟨y, e.symm⟩).elim
        · rfl
      · rw [Finset.forall_mem_insert]
        exact ⟨⟨.inr (), rfl⟩, fun x hx => inc (ht x hx)⟩
      · have hnone (w) : ¬ (Graph i).Adj v w := fun e => hv (hs (covers v w e))
        have hnone' (w) : ¬ (Graph i).Adj w v := fun e => hnone w e.symm
        rw [show (Graph i).comap u = (Graph i).comap g ⊕g (⊥ : SimpleGraph Unit) by
          ext x y; cases x <;> cases y <;> simp [u, hnone, hnone']]
        exact .union hG (.vertex Unit color)
  obtain ⟨W, g, m, hg, _, hall, hG⟩ := extend Finset.univ
  let e := Equiv.ofBijective g ⟨hg, fun x => hall x (Finset.mem_univ x)⟩
  obtain ⟨A, H, t, ht, d, hd, _⟩ := generated_of_cw hG
  refine ⟨hw, A, H, t, ht, ⟨⟨e.symm.trans d, ?_⟩⟩⟩
  intro x y
  change H.Adj (d (e.symm x)) (d (e.symm y)) ↔ _
  rw [← hd]
  change (Graph i).Adj (e (e.symm x)) (e (e.symm y)) ↔ (Graph i).Adj x y
  simp

/-! ### Completeness: compress the expression on a chosen subset of vertices -/

private def Short (i : CliqueWidthInstance) (r : Row) (n : ℕ) :=
  ∃ c : List Row, r ∈ c ∧ c.length + 1 ≤ 2 * n ∧ ∀ p ∈ c, p.length ≤ n ∧ Step i c p

private theorem Step.mono {i : CliqueWidthInstance} {p : Row} {c d : List Row}
    (h : Step i c p) (hcd : c ⊆ d) : Step i d p := by
  refine ⟨h.1, h.2.imp_right ?_⟩
  rintro ⟨u, hu, v, hv, hm⟩
  exact ⟨u, hcd hu, v, hcd hv, hm⟩

private theorem Short.merge {i : CliqueWidthInstance} {p q r : Row} {a b n : ℕ}
    (hp : Short i p a) (hq : Short i q b) (hv : Valid i r) (hm : Merge i.2.1 r p q)
    (hlen : r.length = n) (hn : a + b = n) : Short i r n := by
  obtain ⟨c, hc, hcl, hpc⟩ := hp
  obtain ⟨d, hd, hdl, hqd⟩ := hq
  let t := r :: (c ++ d)
  have hct : c ⊆ t := fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have hdt : d ⊆ t := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  refine ⟨t, List.mem_cons_self, ?_, ?_⟩
  · simp only [t, List.length_cons, List.length_append]; omega
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨hlen.le, hv, .inr ⟨_, hct hc, _, hdt hd, hm⟩⟩
    rcases List.mem_append.mp hu with h | h
    · exact ⟨(hpc _ h).1.trans (by omega), (hpc _ h).2.mono hct⟩
    · exact ⟨(hqd _ h).1.trans (by omega), (hqd _ h).2.mono hdt⟩

private def Rep {V : Type} {n k : ℕ} (s : Finset V) (f : V → Fin n) (m : V → Fin k)
    (r : Row) := ∀ a, a ∈ r ↔ ∃ x ∈ s, ((f x).val, (m x).val) = a

private theorem make_row {i : CliqueWidthInstance} {V : Type} {s : Finset V} (hs : s.Nonempty)
    (f : V → Fin i.1) (m : V → Fin i.2.2) :
    ∃ r, Rep s f m r ∧ Valid i r ∧ r.length = s.card := by
  refine ⟨s.toList.map (fun x => ((f x).val, (m x).val)), ?_, ?_, by simp⟩
  · simp [Rep]
  · obtain ⟨x, hx⟩ := hs
    constructor
    · exact ⟨_, List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩, (f x).isLt⟩
    · intro a ha
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨(f y).isLt, (m y).isLt⟩

/-- Edges still to be added come in complete pairs of distinct label classes. -/
private def Pending {i : CliqueWidthInstance} {V : Type} (G : SimpleGraph V) (f : V → Fin i.1)
    (l : V → Fin i.2.2) :=
  ∀ x y, (Graph i).Adj (f x) (f y) → ¬ G.Adj x y → l x ≠ l y ∧
    ∀ a b, l a = l x → l b = l y → (Graph i).Adj (f a) (f b)

private theorem merge_of_pending {i : CliqueWidthInstance} {V W : Type} {s : Finset (V ⊕ W)}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : V ⊕ W → Fin i.1} {l : V → Fin i.2.2}
    {m : W → Fin i.2.2} {t : V ⊕ W → Fin i.2.2} {p q r : Row}
    (hf : Function.Injective f) (hj : Pending (i := i) (G ⊕g H) f (Sum.elim l m))
    (ht : ∀ a b, Sum.elim l m a = Sum.elim l m b → t a = t b)
    (hp : Rep s.toLeft (f ∘ Sum.inl) l p) (hq : Rep s.toRight (f ∘ Sum.inr) m q)
    (hr : Rep s f t r) : Merge i.2.1 r p q := by
  have hu : Rep s f (Sum.elim l m) (p ++ q) := by
    intro a
    rw [List.mem_append, hp, hq]
    simp [Sum.exists]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb e
    obtain ⟨x, _, rfl⟩ := (hp _).mp ha
    obtain ⟨y, _, rfl⟩ := (hq _).mp hb
    exact Sum.inl_ne_inr (hf (Fin.ext e))
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := (hu _).mp ha
    exact ⟨_, (hr _).mpr ⟨x, hx, rfl⟩, rfl⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := (hr _).mp ha
    exact ⟨_, (hu _).mpr ⟨x, hx, rfl⟩, rfl⟩
  · intro a ha b hb e x hx y hy ex ey
    obtain ⟨u, _, rfl⟩ := (hu _).mp ha
    obtain ⟨v, _, rfl⟩ := (hu _).mp hb
    obtain ⟨w, _, rfl⟩ := (hr _).mp hx
    obtain ⟨z, _, rfl⟩ := (hr _).mp hy
    obtain rfl : w = u := hf (Fin.ext ex)
    obtain rfl : z = v := hf (Fin.ext ey)
    exact congrArg Fin.val (ht _ _ (Fin.ext e))
  · intro a ha b hb e
    obtain ⟨u, _, rfl⟩ := (hp _).mp ha
    obtain ⟨v, _, rfl⟩ := (hq _).mp hb
    obtain ⟨hne, hxy⟩ := hj (.inl u) (.inr v) (by
      simpa [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, Fin.ext_iff] using e) (by simp)
    refine ⟨fun h => hne (Fin.ext h), ?_⟩
    intro x hx y hy ex ey
    obtain ⟨w, _, rfl⟩ := (hu _).mp hx
    obtain ⟨z, _, rfl⟩ := (hu _).mp hy
    simpa [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, Fin.ext_iff] using
      hxy w z (Fin.ext ex) (Fin.ext ey)

/-- Restrict to `s` and allow any coarsening `t` of the final labels. Only a union with both
children meeting `s` contributes a new internal row. -/
private theorem compress {i : CliqueWidthInstance} {V : Type} {G : SimpleGraph V}
    {l : V → Fin i.2.2} (h : Generated i.2.2 V G l) (s : Finset V) (hs : s.Nonempty)
    (f : V → Fin i.1) (hf : Function.Injective f) (hG : G ≤ (Graph i).comap f)
    (hj : Pending (i := i) G f l) (t : V → Fin i.2.2) (ht : ∀ a b, l a = l b → t a = t b) :
    ∃ r, Rep s f t r ∧ Short i r s.card := by
  classical
  induction h with
  | vertex j =>
    obtain ⟨r, hr, hv, he⟩ := make_row (i := i) hs f t
    refine ⟨r, hr, [r], by simp, ?_, ?_⟩
    · have := Finset.card_pos.mpr hs
      simp only [List.length_cons, List.length_nil]; omega
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      refine ⟨he.le, hv, .inl ?_⟩
      intro x hx y hy
      obtain ⟨u, _, rfl⟩ := (hr _).mp hx
      obtain ⟨v, _, rfl⟩ := (hr _).mp hy
      rfl
  | @join V G l a b hab _ ih =>
    refine ih s hs f hf (le_sup_left.trans hG) ?_ t ht
    intro x y e hxy
    by_cases he : (G ⊔ fromRel (fun u v => l u = a ∧ l v = b)).Adj x y
    · rw [sup_adj, fromRel_adj] at he
      obtain ⟨_, hu⟩ := he.resolve_left hxy
      refine ⟨?_, fun u v eu ev => hG (Or.inr ⟨?_, ?_⟩)⟩
      · grind
      · rintro rfl; grind
      · grind
    exact hj x y e he
  | relabel a b _ ih =>
    refine ih s hs f hf hG ?_ t (fun x y e => ht x y (by simp [e]))
    intro x y e hxy
    obtain ⟨hne, h⟩ := hj x y e hxy
    exact ⟨fun eq => hne (by simp [eq]), fun u v eu ev => h u v (by simp [eu]) (by simp [ev])⟩
  | @union V W G H l m _ _ ihl ihr =>
    have left := fun (hl : s.toLeft.Nonempty) => ihl s.toLeft hl (f ∘ Sum.inl)
      (hf.comp Sum.inl_injective) (fun {_ _} e => hG (by simpa using e))
      (fun x y e hxy => by
        obtain ⟨hne, h⟩ := hj (.inl x) (.inl y) e (by simpa using hxy)
        exact ⟨hne, fun u v => h (.inl u) (.inl v)⟩)
    have right := fun (hr : s.toRight.Nonempty) => ihr s.toRight hr (f ∘ Sum.inr)
      (hf.comp Sum.inr_injective) (fun {_ _} e => hG (by simpa using e))
      (fun x y e hxy => by
        obtain ⟨hne, h⟩ := hj (.inr x) (.inr y) e (by simpa using hxy)
        exact ⟨hne, fun u v => h (.inr u) (.inr v)⟩)
    have card := Finset.card_toLeft_add_card_toRight (u := s)
    have := Finset.card_pos.mpr hs
    by_cases hl : s.toLeft.Nonempty
    · by_cases hr : s.toRight.Nonempty
      · obtain ⟨p, hp, sp⟩ := left hl l (fun _ _ e => e)
        obtain ⟨q, hq, sq⟩ := right hr m (fun _ _ e => e)
        obtain ⟨r, hrep, hv, he⟩ := make_row (i := i) hs f t
        exact ⟨r, hrep, sp.merge sq hv (merge_of_pending hf hj ht hp hq hrep) he card⟩
      · have hz := Finset.not_nonempty_iff_eq_empty.mp hr
        obtain ⟨p, hp, sp⟩ := left hl (t ∘ Sum.inl) (fun x y => ht (.inl x) (.inl y))
        rw [hz, Finset.card_empty, Nat.add_zero] at card
        refine ⟨p, ?_, card ▸ sp⟩
        intro a
        rw [hp, Sum.exists]
        simp only [← Finset.mem_toLeft, ← Finset.mem_toRight, hz, Finset.notMem_empty,
          false_and, exists_false, or_false, Function.comp_apply]
    · have hz := Finset.not_nonempty_iff_eq_empty.mp hl
      rw [hz, Finset.card_empty, Nat.zero_add] at card
      obtain ⟨q, hq, sq⟩ := right (Finset.card_pos.mp (by omega)) (t ∘ Sum.inr)
        (fun x y => ht (.inr x) (.inr y))
      refine ⟨q, ?_, card ▸ sq⟩
      intro a
      rw [hq, Sum.exists]
      simp only [← Finset.mem_toLeft, ← Finset.mem_toRight, hz, Finset.notMem_empty,
        false_and, exists_false, false_or, Function.comp_apply]

private theorem check_complete {i : CliqueWidthInstance} (hw : WellFormed i)
    (h : CliqueWidthFeasible i) : ∃ c : List Row, Check i c ∧
      c.length ≤ 2 * (2 * i.2.1.length + 1) ∧ ∀ p ∈ c, p.length ≤ 2 * i.2.1.length + 1 := by
  classical
  obtain ⟨V, G, l, hG, ⟨e⟩⟩ := h
  let _ := Fintype.ofEquiv _ e.toEquiv
  let xs := 0 :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd)
  let s := Finset.univ.filter fun x : V => (e.symm x).val ∈ xs
  have hs : s.Nonempty := by
    refine ⟨e ⟨0, hw.1⟩, ?_⟩
    simp [s, xs]
  have hlen : s.card ≤ 2 * i.2.1.length + 1 := by
    have hsub : s.image (fun x => (e.symm x).val) ⊆ xs.toFinset := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hy).2
    have hb := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    rw [Finset.card_image_of_injective (f := fun x => (e.symm x).val) _
      (Fin.val_injective.comp e.symm.injective)] at hb
    simpa [xs, two_mul] using hb
  obtain ⟨r, hr, c, hrc, hcl, hall⟩ := compress (i := i) hG s hs e.symm e.symm.injective
    (fun {_ _} h => e.symm.map_rel_iff.mpr h) (fun _ _ a b => (b (e.symm.map_rel_iff.mp a)).elim)
    l (fun _ _ e => e)
  refine ⟨c, ⟨hw, fun _ h => (hall _ h).2, r, hrc, ?_⟩, by omega,
    fun p hp => (hall p hp).1.trans hlen⟩
  have key (x : ℕ) (hx : x < i.1) (hm : x ∈ xs) : HasKey r x := by
    have hs' : e ⟨x, hx⟩ ∈ s := by simp [s, hm]
    exact ⟨_, (hr _).mpr ⟨_, hs', rfl⟩, by simp⟩
  intro a ha
  obtain ⟨h₁, h₂, _⟩ := hw.2.2 a ha
  exact ⟨key _ h₁ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem ha))),
    key _ h₂ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ha)))⟩

/-! ### Polynomial-time tests on decoded data -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

section Checks

variable {A B D X : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

/-- A polynomial-time computation with an output specification. Intermediate payloads may
use any encoding of the requested field. The outermost computation produces a Boolean. -/
private def Evaluates [BitstringEncoding X] (f : A → B) (out : X → B → Prop) : Prop :=
  ∃ run : List Bool → X, IsPolyTime run ∧ ∀ x a, bitDecode x = some a → out (run x) (f a)

local notation "payload" => (fun (s : List Bool) a => bitDecode s = some a)
local notation "answer" => (fun (b : Bool) (p : Prop) => b = true ↔ p)

-- Reading either component of a computed pair requires no re-encoding.
private theorem splitPayload {f : A → B × D} (hf : Evaluates f payload) :
    Evaluates (fun a => (f a).1) payload ∧ Evaluates (fun a => (f a).2) payload := by
  obtain ⟨_, h, e⟩ := hf
  exact ⟨⟨_, h.comp polyFirstFrame, fun x a ha => (decode_pair_fields (e x a ha)).1⟩,
    ⟨_, h.comp polyAfterFrame, fun x a ha => (decode_pair_fields (e x a ha)).2⟩⟩

private theorem appendPayload {f g : A → List B} (hf : Evaluates f payload)
    (hg : Evaluates g payload) : Evaluates (fun a => f a ++ g a) payload := by
  obtain ⟨F, hF, ef⟩ := hf
  obtain ⟨G, hG, eg⟩ := hg
  refine ⟨_, StreamScan.polyAppend hF hG, fun x a ha => ?_⟩
  have h₁ := ef x a ha
  have h₂ := eg x a ha
  change (undelimitBlocks (F x)).bind (List.mapM bitDecode) = some (f a) at h₁
  change (undelimitBlocks (G x)).bind (List.mapM bitDecode) = some (g a) at h₂
  obtain ⟨p, hp, hp'⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨q, hq, hq'⟩ := Option.bind_eq_some_iff.mp h₂
  change (undelimitBlocks (F x ++ G x)).bind (List.mapM bitDecode) = _
  rw [blocks_decode_sound hp, blocks_decode_sound hq, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit]
  simp [List.mapM_append, hp', hq']

-- Compose a two-input gate with two computations having the same output specification.
private theorem gate [BitstringEncoding X] {Y : Type} {out : X → Y → Prop}
    (op : Y → Y → Prop) (raw : X → X → Bool)
    (poly : ∀ {u v : List Bool → X}, IsPolyTime u → IsPolyTime v →
      IsPolyTime fun s => raw (u s) (v s))
    (spec : ∀ x y a b, out x a → out y b → (raw x y = true ↔ op a b))
    {f g : A → Y} (hf : Evaluates f out) (hg : Evaluates g out) :
    Evaluates (fun a => op (f a) (g a)) answer := by
  obtain ⟨_, hu, eu⟩ := hf
  obtain ⟨_, hv, ev⟩ := hg
  exact ⟨_, poly hu hv, fun x a h => spec _ _ _ _ (eu x a h) (ev x a h)⟩

-- The two frame loops use the same inner computation. The frame being inspected is
-- paired with the entire outer context so that cross-row comparisons can refer to both.
private theorem frameLoops {l : A → List B} {P : A → B → Prop}
    (hl : Evaluates l payload) (h : Evaluates (fun z : A × B => P z.1 z.2) answer) :
    Evaluates (fun a => ∀ b ∈ l a, P a b) answer ∧
      Evaluates (fun a => ∃ b ∈ l a, P a b) answer := by
  classical
  obtain ⟨L, hL, eL⟩ := hl
  obtain ⟨F, hF, eF⟩ := h
  let test := fun x y => F (delimit x ++ y)
  have ht : IsPolyTime fun s => test (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hF
  have hi : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have body (x a) (ha : bitDecode x = some a) (y b) (hb : bitDecode y = some b) :
      test x y = decide (P a b) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact eF _ (a, b) (by simp [bitDecode_prod_eq, undelimit_delimit, ha, hb])
  constructor
  · refine ⟨_, polyAllF (P := test) ht hi hL, fun x a ha => ?_⟩
    simp only [id_eq, allF_decode (eL x a ha) (body x a ha), List.all_eq_true,
      decide_eq_true_eq]
  · refine ⟨_, polyAnyF (P := test) ht hi hL, fun x a ha => ?_⟩
    simp only [id_eq, anyF_decode (eL x a ha) (body x a ha), List.any_eq_true,
      decide_eq_true_eq]

private theorem distinctPairs {e : A → Row} (he : Evaluates e payload) :
    Evaluates (fun a => (e a).Nodup) answer := by
  obtain ⟨_, hE, eE⟩ := he
  obtain ⟨_, hF, eF⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  exact ⟨_, hE.comp hF, fun x a h => eF _ _ (eE x a h)⟩

private theorem check_tests :
    Evaluates (fun z : CliqueWidthInstance × List Row => Check z.1 z.2) answer := by
  -- Use the same gate rule for logical connectives and comparisons of raw numeric fields.
  have conj {A : Type} [BitstringEncoding A] {f g : A → Prop} :=
    gate (f := f) (g := g) (X := Bool) (out := answer) And Bool.and (combine Bool.and)
      (fun _ _ _ _ h k => Bool.and_eq_true_iff.trans (and_congr h k))
  have disj {A : Type} [BitstringEncoding A] {f g : A → Prop} :=
    gate (f := f) (g := g) (X := Bool) (out := answer) Or Bool.or (combine Bool.or)
      (fun _ _ _ _ h k => Bool.or_eq_true_iff.trans (or_congr h k))
  have impl {A : Type} [BitstringEncoding A] {f g : A → Prop} :=
    gate (f := f) (g := g) (X := Bool) (out := answer) (fun p q => p → q) (fun x y => !x || y)
      (combine (fun x y => !x || y)) (by
        intro x y a b hx hy
        rw [← hx, ← hy]
        cases x <;> cases y <;> decide)
  have same {A : Type} [BitstringEncoding A] {f g : A → ℕ} :=
    gate (f := f) (g := g) (X := List Bool) (out := payload) (Eq (α := ℕ))
      (fun x y => decide (decodeNat x = decodeNat y)) polyNatEq
      (fun x y a b h k => by rw [decide_eq_true_eq, Option.some.inj h, Option.some.inj k])
  have less {A : Type} [BitstringEncoding A] {f g : A → ℕ} :=
    gate (f := f) (g := g) (X := List Bool) (out := payload) (fun x y : ℕ => x < y)
      (fun x y => decide (decodeNat x < decodeNat y)) polyNatLt
      (fun x y a b h k => by rw [decide_eq_true_eq, Option.some.inj h, Option.some.inj k])
  have rev (e : ℕ × ℕ) (es : Row) : (e.2, e.1) ∉ es ↔ ∀ t ∈ es, t ≠ (e.2, e.1) := by
    exact ⟨fun h _ ht he => h (he ▸ ht), fun h ht => h _ ht rfl⟩
  have reject {A : Type} [BitstringEncoding A] : Evaluates (fun _ : A => False) answer :=
    ⟨_, polyHead (polyConst [false]), fun _ _ _ => by simp⟩
  have input {A : Type} [BitstringEncoding A] : Evaluates (fun a : A => a) payload :=
    ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩
  have zero {A : Type} [BitstringEncoding A] : Evaluates (fun _ : A => (0 : ℕ)) payload :=
    ⟨_, polyConst (bitEncode (0 : ℕ)), fun _ _ _ => bitDecode_bitEncode _⟩
  -- Reduce every row condition to comparisons, Boolean gates and bounded loops.
  unfold Check WellFormed Step Valid Merge HasKey
  simp only [rev, fromRel_adj, ne_eq, Prod.ext_iff]
  repeat' first
    | apply conj
    | apply disj
    | refine (frameLoops ?_ ?_).1
    | refine (frameLoops ?_ ?_).2
    | apply impl
    | exact reject
    | apply distinctPairs
    | apply same
    | apply less
    | exact input
    | exact zero
    | apply appendPayload
    | refine (splitPayload ?_).1
    | refine (splitPayload ?_).2

end Checks

private theorem verifier : ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Check i c := by
  obtain ⟨F, hF, eF⟩ := check_tests
  let R := fun z : List Bool × List Bool =>
    (bitDecode (α := CliqueWidthInstance) z.1).isSome &&
      (bitDecode (α := List Row) z.2).isSome && F (delimit z.1 ++ z.2)
  refine ⟨R, ?_, ?_⟩
  · have hrow := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hrow polyDecodable_nat)
    have hc := polyDecodable_list hrow
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have ht := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp hF)
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw ht ?_
    rintro ⟨x, w⟩
    rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, R]
  · intro x w
    cases hx : bitDecode (α := CliqueWidthInstance) x with
    | none => simp [R, hx]
    | some i =>
      cases hw : bitDecode (α := List Row) w with
      | none => simp [R, hw]
      | some c =>
        simpa [R, hx, hw] using eF (delimit x ++ w) (i, c)
          (by rw [bitDecode_prod_eq, undelimit_delimit]; simp [hx, hw])

/-! ### A cubic bit bound and NP membership -/

open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

private theorem short_bits {i : CliqueWidthInstance} {x : List Bool} (hx : bitDecode x = some i)
    {c : List Row} (h : Check i c) (hc : c.length ≤ 2 * (2 * i.2.1.length + 1))
    (hr : ∀ p ∈ c, p.length ≤ 2 * i.2.1.length + 1) :
    (bitEncode c).length ≤ 160 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨N, y, rfl, hn, hy⟩ := decoded_pair_parts hx
  obtain ⟨L, K, rfl, he, hk⟩ := decoded_pair_parts hy
  have hE := decoded_list_length_le he
  have hN : n.size ≤ N.length + 1 := (show decodeNat N = n from Option.some.inj hn) ▸
    size_decodeNat_le N
  have hK : k.size ≤ K.length + 1 := (show decodeNat K = k from Option.some.inj hk) ▸
    size_decodeNat_le K
  simp only [List.length_append, length_delimit]
  let X := 2 * N.length + 1 + (2 * L.length + 1 + K.length) + 1
  dsimp only at hc hr
  have bound (p : Row) (hp : p ∈ c) : (bitEncode p).length ≤ 2 * X * (2 * (3 * X + 1) + 1) := by
    have pair (a) (ha : a ∈ p) : (bitEncode a).length ≤ 3 * X + 1 := by
      obtain ⟨hu, hv⟩ := (h.2.1 p hp).1.2 a ha
      have := Nat.size_le_size hu.le
      have := Nat.size_le_size hv.le
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only at *
      omega
    exact (length_encode_list_le p _ pair).trans (Nat.mul_le_mul_right _ (by
      have := hr p hp
      omega))
  refine (length_encode_list_le c _ bound).trans ?_
  have hlen : c.length ≤ 4 * X := by omega
  refine (Nat.mul_le_mul_right _ hlen).trans ?_
  change 4 * X * (2 * (2 * X * (2 * (3 * X + 1) + 1)) + 1) ≤ 160 * X ^ 3
  have hX : 1 ≤ X := by omega
  have h₁ : X ≤ X ^ 2 := by nlinarith only [hX]
  have h₂ : X ^ 2 ≤ X ^ 3 := by nlinarith only [Nat.mul_le_mul_left X h₁]
  linarith only [h₁, h₂, hX]

/-- **CLIQUE-WIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cliqueWidth_mem_NP :
    cliqueWidthDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨R, hR, h⟩ := verifier
  refine ⟨Polynomial.C 160 * (Polynomial.X + 1) ^ 3, R, hR, fun x => ?_⟩
  cases hx : bitDecode (α := CliqueWidthInstance) x with
  | none => simp [cliqueWidthDec, hx, h]
  | some i =>
    simp only [cliqueWidthDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hcheck, hc, hr⟩ := check_complete hw hf
      exact ⟨bitEncode c, by simpa using short_bits hx hcheck hc hr,
        (h _ _).mpr ⟨i, c, hx, bitDecode_bitEncode c, hcheck⟩⟩
    · rintro ⟨w, _, hw⟩
      obtain ⟨j, c, hj, _, hcheck⟩ := (h x w).mp hw
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact check_sound hcheck

end MetaMathlibExt.Complexity.NPComplete.CliqueWidth
