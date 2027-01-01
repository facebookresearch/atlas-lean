/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelDoubleTest

/-!
# Bounded quantification over taxa and splits

A context describes the meaning of an encoded tuple in an instance. Tests on this tuple
are closed under Boolean operations and quantification over taxa and over sides of edges.
In particular the witnesses to a split condition need not be unique.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel.Queries

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Complexity.PolynomialEncoding

structure Context where
  Raw : Type
  [enc : BitstringEncoding Raw]
  State : AbsInst → Type
  meaning : Raw → ∀ I, State I → Prop
  input : Raw → SInst
  poly : PolyRaw input
  rep : ∀ z I v, meaning z I v → Rep (input z) I

attribute [instance] Context.enc

abbrev Term (Γ : Context) (A : AbsInst → Type) := ∀ I, Γ.State I → A I
abbrev Formula (Γ : Context) := ∀ I, Γ.State I → Prop
abbrev Leaf (I : AbsInst) := Fin I.m
abbrev Side (I : AbsInst) := Finset (Leaf I)

def Test (Γ : Context) (P : Formula Γ) : Prop :=
  ∃ p : Γ.Raw → Bool, PolyRaw p ∧ ∀ z I v, Γ.meaning z I v → (p z = true ↔ P I v)

def Name (Γ : Context) (x : Term Γ Leaf) : Prop :=
  ∃ f : Γ.Raw → ℕ, PolyRaw f ∧ ∀ z I v, Γ.meaning z I v → f z = (x I v).val

def Store (Γ : Context) (t : Term Γ Side) : Prop :=
  ∃ f : Γ.Raw → List ℕ, PolyRaw f ∧ ∀ z I v, Γ.meaning z I v → finsetOf I.m (f z) = t I v

variable {Γ : Context} {p q : Formula Γ} {x y : Term Γ Leaf} {s t : Term Γ Side}

theorem Test.congr (hp : Test Γ p) (h : ∀ I v, p I v ↔ q I v) : Test Γ q := by
  obtain ⟨f, hf, he⟩ := hp
  exact ⟨f, hf, fun z I v h₀ => (he z I v h₀).trans (h I v)⟩

theorem Test.const (Γ : Context) (P : Prop) : Test Γ (fun _ _ => P) := by
  classical
  exact ⟨_, PolyRaw.const (decide P), fun _ _ _ _ => by simp⟩

theorem Test.and (hp : Test Γ p) (hq : Test Γ q) : Test Γ (fun I v => p I v ∧ q I v) := by
  obtain ⟨f, hf, he⟩ := hp
  obtain ⟨g, hg, he'⟩ := hq
  exact ⟨_, PolyRaw.boolOp (· && ·) hf hg, fun z I v h => by
    simp only [Bool.and_eq_true, he z I v h, he' z I v h]⟩

theorem Test.not (hp : Test Γ p) : Test Γ (fun I v => ¬ p I v) := by
  obtain ⟨f, hf, he⟩ := hp
  exact ⟨_, hf.ite (.const false) (.const true), fun z I v h => by simp [← he z I v h]⟩

theorem Test.or (hp : Test Γ p) (hq : Test Γ q) : Test Γ (fun I v => p I v ∨ q I v) :=
  (hp.not.and hq.not).not.congr fun _ _ => by tauto

theorem Test.imp (hp : Test Γ p) (hq : Test Γ q) : Test Γ (fun I v => p I v → q I v) :=
  (hp.not.or hq).congr fun _ _ => by tauto

theorem Test.iff (hp : Test Γ p) (hq : Test Γ q) : Test Γ (fun I v => p I v ↔ q I v) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ _ => by tauto

theorem Test.finite {ι : Type} [Finite ι] {P : ι → Formula Γ} (h : ∀ i, Test Γ (P i)) :
    Test Γ (fun I v => ∀ i, P i I v) := by
  obtain ⟨_⟩ := nonempty_fintype ι
  have all (l : List ι) : Test Γ (fun I v => ∀ i ∈ l, P i I v) := by
    induction l with
    | nil => exact (Test.const Γ True).congr (by simp)
    | cons i l ih => exact ((h i).and ih).congr (by simp)
  exact (all Finset.univ.toList).congr (by simp)

theorem Name.eq (hx : Name Γ x) (hy : Name Γ y) : Test Γ (fun I v => x I v = y I v) := by
  obtain ⟨f, hf, h₁⟩ := hx
  obtain ⟨g, hg, h₂⟩ := hy
  exact ⟨_, PolyRaw.comp (g := fun q : ℕ × ℕ => decide (q.1 = q.2)) (PolyRaw.pair hf hg)
    PolyRaw.natEq, fun z I v h => by simp [h₁ z I v h, h₂ z I v h, Fin.ext_iff]⟩

theorem Name.mem (hx : Name Γ x) (hs : Store Γ s) : Test Γ (fun I v => x I v ∈ s I v) := by
  obtain ⟨f, hf, h₁⟩ := hx
  obtain ⟨g, hg, h₂⟩ := hs
  exact ⟨_, PolyRaw.comp (g := fun q : ℕ × List ℕ => memN q.1 q.2) (PolyRaw.pair hf hg)
    polyRaw_memN, fun z I v h => by simp only [memN_iff, h₁ z I v h, ← h₂ z I v h, mem_finsetOf]⟩

theorem empty (Γ : Context) : Store Γ (fun _ _ => ∅) :=
  ⟨_, PolyRaw.nil, fun _ _ _ _ => by ext; simp [mem_finsetOf]⟩

theorem Store.insert (hs : Store Γ s) (hx : Name Γ x) :
    Store Γ (fun I v => insert (x I v) (s I v)) := by
  obtain ⟨f, hf, h₁⟩ := hx
  obtain ⟨g, hg, h₂⟩ := hs
  exact ⟨_, PolyRaw.cons hf hg, fun z I v h => by
    simp only [h₁ z I v h, ← h₂ z I v h]
    ext; simp [mem_finsetOf, Fin.ext_iff]⟩

structure Domain (A : AbsInst → Type) (R : Type) [BitstringEncoding R] where
  code : ∀ I, R → A I → Prop
  valid : ∀ I, A I → Prop
  values : SInst → List R
  poly : PolyRaw values
  sound : ∀ s I, Rep s I → ∀ u ∈ values s, ∃ a, code I u a ∧ valid I a
  covers : ∀ s I, Rep s I → ∀ a, valid I a → ∃ u ∈ values s, code I u a

variable {A : AbsInst → Type} {R : Type} [BitstringEncoding R]

abbrev bind (Γ : Context) (d : Domain A R) : Context where
  Raw := Γ.Raw × R
  State := fun I => Γ.State I × A I
  meaning := fun z I v => Γ.meaning z.1 I v.1 ∧ d.code I z.2 v.2
  input := fun z => Γ.input z.1
  poly := PolyRaw.comp (f := fun z : Γ.Raw × R => z.1) PolyRaw.fst Γ.poly
  rep := fun _ I _ h => Γ.rep _ I _ h.1

theorem Test.up (hp : Test Γ p) (d : Domain A R) : Test (bind Γ d) (fun I v => p I v.1) := by
  obtain ⟨f, hf, hh⟩ := hp
  exact ⟨_, PolyRaw.comp (f := fun z : Γ.Raw × R => z.1) PolyRaw.fst hf,
    fun z I v h => hh z.1 I v.1 h.1⟩

theorem Name.up (hx : Name Γ x) (d : Domain A R) : Name (bind Γ d) (fun I v => x I v.1) := by
  obtain ⟨f, hf, hh⟩ := hx
  exact ⟨_, PolyRaw.comp (f := fun z : Γ.Raw × R => z.1) PolyRaw.fst hf,
    fun z I v h => hh z.1 I v.1 h.1⟩

theorem Store.up (hs : Store Γ s) (d : Domain A R) : Store (bind Γ d) (fun I v => s I v.1) := by
  obtain ⟨f, hf, hh⟩ := hs
  exact ⟨_, PolyRaw.comp (f := fun z : Γ.Raw × R => z.1) PolyRaw.fst hf,
    fun z I v h => hh z.1 I v.1 h.1⟩

theorem existsIn (d : Domain A R) {P : ∀ I, Γ.State I → A I → Prop}
    (hp : Test (bind Γ d) (fun I v => P I v.1 v.2)) :
    Test Γ (fun I v => ∃ a, d.valid I a ∧ P I v a) := by
  obtain ⟨p, hp, he⟩ := hp
  have hl : PolyRaw (fun z => d.values (Γ.input z)) := PolyRaw.comp Γ.poly d.poly
  refine ⟨_, rawAnyIn hl hp, fun z I v h => ?_⟩
  rw [anyIn_iff]
  constructor
  · rintro ⟨u, hu, hpu⟩
    obtain ⟨a, ha, hv⟩ := d.sound _ _ (Γ.rep _ _ _ h) u hu
    exact ⟨a, hv, (he (z, u) I (v, a) ⟨h, ha⟩).mp hpu⟩
  · rintro ⟨a, hv, ha⟩
    obtain ⟨u, hu, he'⟩ := d.covers _ _ (Γ.rep _ _ _ h) _ hv
    exact ⟨u, hu, (he (z, u) I (v, a) ⟨h, he'⟩).mpr ha⟩

def nums (s : SInst) : List ℕ := (List.range (s.2.1.length + 1)).flatMap fun n =>
  if decide (n < s.1) then [n] else []

theorem poly_nums : PolyRaw nums := by
  have hr : PolyRaw (fun s : SInst => List.range (s.2.1.length + 1)) :=
    (PolyRaw.comp (f := fun s : SInst => ([] : List ℕ) :: s.2.1)
      (g := fun l : List (List ℕ) => List.range l.length)
      (PolyRaw.cons (PolyRaw.const []) polyRaw_s21) PolyRaw.rangeLength).congr fun _ => by simp
  exact PolyRaw.listFlatMap (h := fun s : SInst => List.range (s.2.1.length + 1))
    (f := fun s n => if decide (n < s.1) then [n] else []) hr
    (PolyRaw.ite (rawLT PolyRaw.snd (rawLeft PolyRaw.fst)) (PolyRaw.singleton PolyRaw.snd)
      PolyRaw.nil)

theorem mem_nums {s : SInst} {I} (hr : Rep s I) (n : ℕ) : n ∈ nums s ↔ n < I.m := by
  rw [nums, flatMap_filter_eq, List.mem_filter, List.mem_range, decide_eq_true_eq, hr.1]
  refine ⟨And.right, fun hn => ⟨?_, hn⟩⟩
  have hc := hr.2.2.2.2.1
  rw [hr.1] at hc
  have := m_le_length hr.2.1 hc
  omega

def taxa : Domain Leaf ℕ where
  code := fun _ n x => n = x.val
  valid := fun _ _ => True
  values := nums
  poly := poly_nums
  sound := fun _ _ hr n hn => ⟨⟨n, (mem_nums hr n).mp hn⟩, rfl, trivial⟩
  covers := fun _ _ hr x _ => ⟨x.val, (mem_nums hr _).mpr x.isLt, rfl⟩

theorem here (Γ : Context) : Name (bind Γ taxa) (fun _ p => p.2) :=
  ⟨_, PolyRaw.snd, fun _ _ _ h => h.2⟩

theorem exLeaf {P : ∀ I, Γ.State I → Leaf I → Prop}
    (h : Test (bind Γ taxa) (fun I v => P I v.1 v.2)) : Test Γ (fun I v => ∃ a, P I v a) :=
  (existsIn taxa (P := P) h).congr (by simp [taxa])

theorem allLeaf {P : ∀ I, Γ.State I → Leaf I → Prop}
    (h : Test (bind Γ taxa) (fun I v => P I v.1 v.2)) : Test Γ (fun I v => ∀ a, P I v a) :=
  (exLeaf (P := fun I v a => ¬ P I v a) h.not).not.congr (by simp)

theorem Store.ofMem (t : Term Γ Side)
    (h : Test (bind Γ taxa) (fun I v => v.2 ∈ t I v.1)) : Store Γ t := by
  obtain ⟨p, hp, he⟩ := h
  have hl := PolyRaw.comp Γ.poly poly_nums
  have hraw := PolyRaw.listFlatMap (h := fun z => nums (Γ.input z))
    (f := fun z y => if p (z, y) then [y] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)
  refine ⟨_, hraw, fun z I v hz => ?_⟩
  ext i
  have h₀ := he (z, i.val) I (v, i) ⟨hz, rfl⟩
  simp only [mem_finsetOf, flatMap_filter_eq, List.mem_filter, mem_nums (Γ.rep _ _ _ hz),
    i.isLt, true_and]
  exact h₀

theorem Store.eq (hs : Store Γ s) (ht : Store Γ t) : Test Γ (fun I v => s I v = t I v) := by
  have h := (here Γ).mem (hs.up taxa)
  have h' := (here Γ).mem (ht.up taxa)
  exact (allLeaf (P := fun I v x => x ∈ s I v ↔ x ∈ t I v) (h.iff h')).congr fun _ _ =>
    Finset.ext_iff.symm

theorem Store.sub (hs : Store Γ s) (ht : Store Γ t) : Test Γ (fun I v => s I v ⊆ t I v) := by
  have h := (here Γ).mem (hs.up taxa)
  have h' := (here Γ).mem (ht.up taxa)
  exact (allLeaf (P := fun I v x => x ∈ s I v → x ∈ t I v) (h.imp h')).congr fun _ _ =>
    ⟨fun h _ => h _, fun h _ he => h he⟩

theorem Store.compl (hs : Store Γ s) : Store Γ (fun I v => (s I v)ᶜ) :=
  Store.ofMem _ (((here Γ).mem (hs.up taxa)).not.congr fun _ _ => Finset.mem_compl.symm)

theorem Store.inter (hs : Store Γ s) (ht : Store Γ t) : Store Γ (fun I v => s I v ∩ t I v) :=
  Store.ofMem _ ((((here Γ).mem (hs.up taxa)).and ((here Γ).mem (ht.up taxa))).congr
    fun _ _ => Finset.mem_inter.symm)

theorem Store.union (hs : Store Γ s) (ht : Store Γ t) : Store Γ (fun I v => s I v ∪ t I v) :=
  Store.ofMem _ ((((here Γ).mem (hs.up taxa)).or ((here Γ).mem (ht.up taxa))).congr
    fun _ _ => Finset.mem_union.symm)

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

def tree (u : Bool) (I : AbsInst) := if u then I.T else I.T'

def sides (u : Bool) (s : SInst) := if u then s.2.1 else s.2.2.1

theorem sides_spec {s I} (h : Rep s I) (u : Bool) : ListsSplits (sides u s) (tree u I) := by
  cases u
  · exact h.2.2.1
  · exact h.2.1

theorem rawSides (u : Bool) : PolyRaw (sides u) := by
  cases u
  · exact polyRaw_s221
  · exact polyRaw_s21

def edges (u : Bool) : Domain Side (List ℕ) where
  code := fun I l S => finsetOf I.m l = S
  valid := fun I S => S ∈ edgeSplits (tree u I)
  values := sides u
  poly := rawSides u
  sound := fun _ _ hr l hl => ⟨_, rfl, (sides_spec hr u _).mpr ⟨l, hl, rfl⟩⟩
  covers := fun _ _ hr _ ha => (sides_spec hr u _).mp ha

theorem topList {s I} (h : Rep s I) : finsetOf I.m (nums s) = Finset.univ := by
  ext z; simp [mem_finsetOf, mem_nums h]

def clusters (u : Bool) : Domain Side (List ℕ) where
  code := fun I l S => finsetOf I.m l = S
  valid := fun I S => ChainCond (tree u I) S
  values := fun s => [] :: nums s :: sides u s
  poly := PolyRaw.cons PolyRaw.nil (PolyRaw.cons poly_nums (rawSides u))
  sound := by
    intro s I hr l hl
    refine ⟨_, rfl, ?_⟩
    simp only [List.mem_cons] at hl
    rcases hl with rfl | rfl | hl
    · have h : finsetOf I.m [] = ∅ := by ext; simp [mem_finsetOf]
      simp [h, ChainCond]
    · simp [topList hr, ChainCond]
    · exact fun _ _ => (sides_spec hr u _).mpr ⟨l, hl, rfl⟩
  covers := by
    intro s I hr S hs
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨[], by simp, by ext; simp [mem_finsetOf, h]⟩
    rcases Sᶜ.eq_empty_or_nonempty with h' | h'
    · have he : S = Finset.univ := by rw [← compl_compl S, h', Finset.compl_empty]
      exact ⟨nums s, by simp, (topList hr).trans he.symm⟩
    obtain ⟨l, hl, he⟩ := (sides_spec hr u _).mp (hs h h')
    exact ⟨l, by simp [hl], he⟩

theorem edgeHere (Γ : Context) (u : Bool) : Store (bind Γ (edges u)) (fun _ v => v.2) :=
  ⟨_, PolyRaw.snd, fun _ _ _ h => h.2⟩

theorem clusterHere (Γ : Context) (u : Bool) : Store (bind Γ (clusters u)) (fun _ v => v.2) :=
  ⟨_, PolyRaw.snd, fun _ _ _ h => h.2⟩

theorem exEdge (u : Bool) {P : ∀ I, Γ.State I → Side I → Prop}
    (h : Test (bind Γ (edges u)) (fun I v => P I v.1 v.2)) :
    Test Γ (fun I v => ∃ A ∈ edgeSplits (tree u I), P I v A) := existsIn (edges u) (P := P) h

theorem exCluster (u : Bool) {P : ∀ I, Γ.State I → Side I → Prop}
    (h : Test (bind Γ (clusters u)) (fun I v => P I v.1 v.2)) :
    Test Γ (fun I v => ∃ A, ChainCond (tree u I) A ∧ P I v A) := existsIn (clusters u) (P := P) h

theorem Store.edge (hs : Store Γ s) (u : Bool) :
    Test Γ (fun I v => s I v ∈ edgeSplits (tree u I)) :=
  (exEdge u (P := fun I v A => A = s I v) ((edgeHere Γ u).eq (hs.up _))).congr fun _ _ => by simp

theorem Store.cond (hs : Store Γ s) (u : Bool) :
    Test Γ (fun I v => ChainCond (tree u I) (s I v)) :=
  (exCluster u (P := fun I v A => A = s I v) ((clusterHere Γ u).eq (hs.up _))).congr
    fun _ _ => by simp

/- The initial configuration has no bound variables. -/
def initial : Context where
  Raw := SInst
  State := fun _ => Unit
  meaning := fun s I _ => Rep s I
  input := id
  poly := PolyRaw.id
  rep := fun _ _ _ hr => hr

theorem test_drop (δ : ℕ) {P : LeafTest}
    (hp : Test (bind initial taxa) (fun I v => P I v.2))
    (hb : ∀ I x, P I x → 3 ≤ I.m) : ∃ f, (dropRule δ P).SImpl f := by
  obtain ⟨g, hg, h⟩ := hp
  have hraw : PolyRaw (fun s : SInst => (nums s).flatMap fun n => if g (s, n) then [n] else []) :=
    PolyRaw.listFlatMap (h := nums) (f := fun s n => if g (s, n) then [n] else []) poly_nums
      (PolyRaw.ite hg (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)
  refine ⟨_, dropRule_simpl δ hraw ?_ hb⟩
  intro s I hr n
  rw [flatMap_filter_eq, List.mem_filter, mem_nums hr]
  constructor
  · rintro ⟨hn, h₁⟩
    exact ⟨⟨n, hn⟩, rfl, (h (s, n) I ((), ⟨n, hn⟩) ⟨hr, rfl⟩).mp h₁⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x.isLt, (h (s, x.val) I ((), x) ⟨hr, rfl⟩).mpr hx⟩

end WantedExt.Biology.TBRKernelWanted.Kernel.Queries
