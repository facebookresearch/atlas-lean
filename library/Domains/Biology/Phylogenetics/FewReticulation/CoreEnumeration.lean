/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.Layout
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

/-!
# Enumeration of reduced forest shapes

Once the component containing each parent mark is specified, the cycle test is finite and the
remaining shortcut exclusions are local forbidden pairs in the component trees. The ordered split
recurrence enumerates precisely the independently admissible shapes.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalCoreTable

/-- Add two coefficient lists in increasing degree order. -/
def plus : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: plus as bs

/-- Cauchy product of two coefficient lists. -/
def times : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, q => plus (q.map (a * ·)) (0 :: times as q)

/-- The indices present in a bit mask. -/
def inds (s : ℕ) := (List.range s.log2.succ).filter s.testBit

/-- Pack a list of indices into a bit mask by setting the bit at each listed index. -/
def bitsum (ids : List ℕ) : ℕ := ids.foldl (fun s i => s ||| 2^i) 0

/-- Split-count recurrence on a subset of distinct parent marks. -/
def rooted (ban : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, s => if s = 0 then [1] else []
  | d+1, s => match inds s with
    | [] => [1]
    | i :: rest =>
      let unary := ((i :: rest).filter (fun j => ban j &&& s == 0)).foldl
        (fun v j => plus v (rooted ban d (s - 2^j))) []
      let split := (rest.sublists.filter (· != rest)).foldl (fun v js =>
        let t := bitsum (i :: js)
        plus v (times (rooted ban d t) (rooted ban d (s-t)))) []
      plus unary (0 :: split)

/-- Evaluate the recurrence to the maximum possible height of a strict submask chain. -/
def treePoly (mask : ℕ) (ban : ℕ → ℕ) := rooted ban (inds mask).length mask

/-- Source components of the two parents in order of increasing target component. -/
abbrev Pattern := List (ℕ × ℕ)

/-- All increasing component incidences, with the two sources sorted in each pair. -/
def patterns : ℕ → List Pattern
  | 0 => [[]]
  | k+1 => (patterns k).flatMap fun p => (List.range (k+1)).flatMap fun a =>
      ((List.range (k+1)).filter (a ≤ ·)).map fun b => p ++ [(a,b)]

/-- Both source-component indices in target and parent order. -/
def sources (p : Pattern) := p.flatMap fun (a,b) => [a,b]

/-- Pack the indices satisfying a test into a bit mask. -/
def masksOf (n : ℕ) (test : ℕ → Bool) :=
  ((List.range n).filter test).foldl (fun m i => m ||| 2^i) 0

/-- Descendant component mask in a topologically ordered incidence pattern. -/
def reach (p : Pattern) (i : ℕ) :=
  p.zipIdx.foldl (fun s ((a,b),j) =>
    if s.testBit a || s.testBit b then s ||| 2^(j+1) else s) (2^i : ℕ)

/-- Test whether a proposed ordering puts both source components before their target. -/
def admissibleOrder (p : Pattern) (o : List ℕ) :=
  p.zipIdx.all fun ((a,b),j) => o.idxOf a < o.idxOf (j+1) && o.idxOf b < o.idxOf (j+1)

/-- Labelled core polynomial for a fixed pattern, scaled by its multiplicity. -/
def patternPoly (p : Pattern) : List ℕ := Id.run do
  let k := p.length
  let c := (sources p).toArray
  let desc := ((List.range (k+1)).map (reach p)).toArray
  let ban := (List.range (2*k)).map fun i => masksOf (2*k) fun j =>
    c[j]! == c[i]! && ((j == i ^^^ 1) || desc[1+j/2]!.testBit c[i ^^^ 1]!)
  let orders := ((List.range k).map (·+1)).permutations.countP (fun o => admissibleOrder p (0::o))
  let named := k.factorial * 2^(p.countP fun (a,b) => a != b) / orders
  let val := (List.range (k+1)).foldl (fun acc v =>
    times acc (treePoly (masksOf (2*k) fun i => c[i]! == v) (fun j => ban.toArray[j]!))) [named]
  return val.reverse.dropWhile (· == 0) |>.reverse

/-- Sum over the increasing component patterns. -/
def table (k : ℕ) := ((patterns k).map patternPoly).foldl plus []

/-- Finite recurrence for one reticulation, indexed from zero split vertices. -/
theorem table_one : table 1 = [0,1] := by cbv

/-- Finite recurrence for two reticulations, indexed from zero split vertices. -/
theorem table_two : table 2 = [0,16,42,15] := by cbv

/-- Finite recurrence for three reticulations, indexed from zero split vertices. -/
theorem table_three : table 3 = [0,768,5016,8682,5049,945] := by cbv

end NormalCoreTable

namespace NormalReach
open Relation
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Add to a reachable set all destinations of one further edge. -/
def step (r : A → A → Bool) (s : Finset A) : Finset A :=
  s ∪ Finset.univ.filter (fun v => ∃ w ∈ s, r w v = true)

/-- Iterate strict reachability expansion from the initial frontier. -/
def grow (r : A → A → Bool) : ℕ → Finset A → Finset A
  | 0,s => s
  | n+1,s => step r (grow r n s)

private theorem growing (r : A → A → Bool) (s : Finset A) (n : ℕ) :
    s ⊆ grow r n s := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans Finset.subset_union_left

private theorem alternative (r : A → A → Bool) (s : Finset A) (n : ℕ) :
    step r (grow r n s) = grow r n s ∨ s.card + n ≤ (grow r n s).card := by
  induction n with
  | zero => right; simp [grow]
  | succ n ih =>
    by_cases h : step r (grow r n s) = grow r n s
    · exact .inl (by simp only [grow,h])
    · have inc : grow r n s ⊂ step r (grow r n s) := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, Ne.symm h⟩
      have lt := Finset.card_lt_card inc
      right
      change s.card + (n+1) ≤ (step r (grow r n s)).card
      have lower := ih.resolve_left h
      omega

private theorem saturated (r : A → A → Bool) (s : Finset A) :
    step r (grow r (Fintype.card A) s) = grow r (Fintype.card A) s := by
  by_contra ne
  have bound := (alternative r s (Fintype.card A)).resolve_left ne
  have lt := Finset.card_lt_card (show grow r (Fintype.card A) s ⊂ step r (grow r (Fintype.card
    A) s)
    from Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,Ne.symm ne⟩)
  have top := Finset.card_le_univ (step r (grow r (Fintype.card A) s))
  omega

/-- Finite row of the strict transitive closure. -/
def row (r : A → A → Bool) (a : A) : Finset A :=
  grow r (Fintype.card A) (Finset.univ.filter (fun b => r a b = true))

/-- The finite row contains exactly vertices reachable by a nonempty path. -/
theorem mem_row {r : A → A → Bool} {a b : A} :
    b ∈ row r a ↔ TransGen (fun i j => r i j = true) a b := by
  let s := Finset.univ.filter fun v => r a v = true
  constructor
  · suffices ∀ n c, c ∈ grow r n s → TransGen (fun i j => r i j = true) a c from this _ _
    intro n
    induction n with
    | zero => intro c hc; exact .single (Finset.mem_filter.mp hc).2
    | succ n ih =>
      intro c hc
      rcases Finset.mem_union.mp hc with old | new
      · exact ih _ old
      · obtain ⟨w,old,e⟩ := (Finset.mem_filter.mp new).2
        exact (ih _ old).tail e
  · intro path
    induction path with
    | single e => exact growing r s _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    | tail _ e ih =>
      change _ ∈ grow r (Fintype.card A) s
      rw [← saturated r s]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,ih,e⟩)

end NormalReach

namespace NormalCoreCensus
open NormalPruning
variable {M : Type*} [DecidableEq M]

/-- The marks, in preorder. -/
def names : Core M → List M
  | .tip i => [i]
  | .mark i t => i :: names t
  | .fork l r => names l ++ names r

/-- Number of essential binary splits. -/
def branches : Core M → ℕ
  | .tip _ => 0
  | .mark _ t => branches t
  | .fork l r => branches l + branches r + 1

/-- A nonempty core always contains a mark. -/
theorem names_nonempty (t : Core M) : (names t).toFinset.Nonempty := by
  induction t with
  | tip i | mark i => exact ⟨i,List.mem_toFinset.mpr List.mem_cons_self⟩
  | fork l r hl hr => obtain ⟨i, hi⟩ := hl; exact ⟨i,
    by simpa [names] using Or.inl (b := i ∈ names r) (List.mem_toFinset.mp hi)⟩

omit [DecidableEq M] in
/-- Occurrence agrees with the concrete preorder list used during enumeration. -/
theorem occurs_iff_mem {t : Core M} {i : M} : t.signature.occurs i ↔ i ∈ names t := by
  induction t with
  | tip j => change (i = j ∨ False) ↔ _; simp [names]
  | mark j t ih => change (i = j ∨ t.signature.occurs i) ↔ _; simp [names, ih]
  | fork l r hl hr => change (l.signature.occurs i ∨ r.signature.occurs i) ↔ _; simp [names, hl, hr]

/-- Each mark is used once and no forbidden strict ancestry occurs. -/
def Fits (ban : M → M → Prop) (s : Finset M) (t : Core M) : Prop :=
  (names t).Nodup ∧ (names t).toFinset = s ∧ ∀ a b, t.signature.before a b → ¬ ban a b

private theorem fits_tip {ban : M → M → Prop} {s : Finset M} {i : M} : Fits ban s (.tip i) ↔ s
  = {i} := by
  change ([i].Nodup ∧ [i].toFinset = s ∧ ∀ a b, (a = i ∧ False ∨ False) → ¬ ban a b) ↔ _
  simp [eq_comm]

private theorem fits_mark {ban : M → M → Prop} {s : Finset M} {i : M} {c : Core M} :
    Fits ban s (.mark i c) ↔ i ∈ s ∧ (∀ j ∈ s.erase i, ¬ ban i j) ∧ Fits ban (s.erase i) c := by
  change ((i :: names c).Nodup ∧ (i :: names c).toFinset = s ∧
    ∀ a b, ((a = i ∧ c.signature.occurs b) ∨ c.signature.before a b) → ¬ban a b) ↔ _
  simp only [List.nodup_cons, List.toFinset_cons, occurs_iff_mem]
  constructor
  · rintro ⟨⟨hi,nd⟩, rfl, before⟩
    have eq : (insert i (names c).toFinset).erase i = (names c).toFinset := by simp [hi]
    refine ⟨Finset.mem_insert_self _ _, fun j hj => before i j (.inl ⟨rfl, ?_⟩),
      nd, eq.symm, fun a b ab => before a b (.inr ab)⟩
    exact List.mem_toFinset.mp (eq ▸ hj)
  · rintro ⟨hi, dis, nd, key, before⟩
    have hn : i ∉ names c := by
      intro mem
      exact Finset.notMem_erase i s (key ▸ List.mem_toFinset.mpr mem)
    refine ⟨⟨hn,nd⟩, key ▸ Finset.insert_erase hi, ?_⟩
    rintro a b (⟨rfl, hb⟩ | ab)
    · exact dis b (key ▸ List.mem_toFinset.mpr hb)
    · exact before a b ab

private theorem fits_fork {ban : M → M → Prop} {s : Finset M} {l r : Core M} :
    Fits ban s (.fork l r) ↔ ∃ t ⊆ s, t.Nonempty ∧ (s \ t).Nonempty ∧
      Fits ban t l ∧ Fits ban (s \ t) r := by
  change ((names l ++ names r).Nodup ∧ (names l ++ names r).toFinset = s ∧
    ∀ a b, (l.signature.before a b ∨ r.signature.before a b) → ¬ban a b) ↔ _
  simp only [List.nodup_append, List.toFinset_append]
  constructor
  · rintro ⟨⟨nl,nr,dis⟩,rfl, before⟩
    have dj : Disjoint (names l).toFinset (names r).toFinset := by
      apply Finset.disjoint_left.mpr
      intro a hl hr
      exact dis a (List.mem_toFinset.mp hl) a (List.mem_toFinset.mp hr) rfl
    have eq : ((names l).toFinset ∪ (names r).toFinset) \ (names l).toFinset = (names
      r).toFinset := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      grind [Finset.disjoint_left.mp dj]
    refine ⟨_, Finset.subset_union_left, names_nonempty l, (by rw [eq]; exact names_nonempty r),
      ⟨nl,rfl,?_⟩,
      nr,eq.symm,?_⟩
    · exact fun a b ab => before a b (.inl ab)
    · exact fun a b ab => before a b (.inr ab)
  · rintro ⟨t,ts,-,-,⟨nl,el,bl⟩,nr,er,br⟩
    refine ⟨⟨nl,nr,?_⟩, ?_, fun a b ab => ab.elim (bl a b) (br a b)⟩
    · intro i hi j hj eq
      subst j
      exact (Finset.mem_sdiff.mp (er ▸ List.mem_toFinset.mpr hj)).2 (el ▸ List.mem_toFinset.mpr hi)
    · rw [el,er]; exact Finset.union_sdiff_of_subset ts

/-- Legal partitions at an ordered binary fork. Both orientations are retained. -/
def parts (s : Finset M) : Finset (Finset M) :=
  s.powerset.filter fun t => t.Nonempty ∧ (s \ t).Nonempty

/-- Enumerate one component, with a fuel bound on its number of marks. -/
noncomputable def enumerate (ban : M → M → Prop) : ℕ → Finset M → Finset (Core M)
  | 0, _ => ∅
  | d+1, s => by
    classical
    exact ((s.filter (fun i => s = {i})).image Core.tip ∪
      (s.filter fun i => ∀ j ∈ s.erase i, ¬ ban i j).biUnion (fun i =>
        (enumerate ban d (s.erase i)).image (Core.mark i))) ∪
      (parts s).biUnion (fun t =>
        ((enumerate ban d t) ×ˢ (enumerate ban d (s \ t))).image (fun lr => Core.fork lr.1 lr.2))

private theorem tip_mem (ban : M → M → Prop) {s : Finset M} {i : M} (d : ℕ) :
    Core.tip i ∈ enumerate ban (d+1) s ↔ s = {i} := by
  classical
  simp [enumerate, Finset.mem_image]
  grind [Finset.mem_singleton_self]

private theorem mark_mem {ban : M → M → Prop} {s : Finset M} {i : M} {c : Core M} {d : ℕ} :
    Core.mark i c ∈ enumerate ban (d+1) s ↔ i ∈ s ∧ (∀ j ∈ s.erase i, ¬ ban i j) ∧
      c ∈ enumerate ban d (s.erase i) := by
  classical
  simp [enumerate, Finset.mem_image, and_assoc]

private theorem fork_mem {ban : M → M → Prop} {s : Finset M} {l r : Core M} {d : ℕ} :
    Core.fork l r ∈ enumerate ban (d+1) s ↔ ∃ t ∈ parts s,
      l ∈ enumerate ban d t ∧ r ∈ enumerate ban d (s \ t) := by
  classical
  simp [enumerate, Finset.mem_image, Prod.exists]

private theorem smaller_parts {s t : Finset M} (h : t ∈ parts s) :
    t.card < s.card ∧ (s \ t).card < s.card := by
  obtain ⟨hs, ht, hst⟩ := Finset.mem_filter.mp h
  have sub := Finset.mem_powerset.mp hs
  have eq := Finset.card_sdiff_add_card_eq_card sub
  have a := Finset.card_pos.mpr ht
  have b := Finset.card_pos.mpr hst
  omega

/-- The enumeration includes exactly the components with the specified mark set and
forbidden strict-ancestor pairs; no source-paper enumeration is assumed. -/
theorem enumerate_correct {ban : M → M → Prop} {s : Finset M} {t : Core M} {d : ℕ}
    (bound : s.card ≤ d) : t ∈ enumerate ban d s ↔ Fits ban s t := by
  induction d generalizing s t with
  | zero =>
    have empty := Finset.card_eq_zero.mp (Nat.le_zero.mp bound)
    simp only [enumerate, Finset.notMem_empty, false_iff]
    intro fit
    exact Finset.not_nonempty_empty (empty ▸ fit.2.1 ▸ names_nonempty t)
  | succ d ih =>
    cases t with
    | tip i => rw [tip_mem, fits_tip]
    | mark i t =>
      rw [mark_mem, fits_mark]
      apply and_congr_right
      intro hi
      rw [ih (by rw [Finset.card_erase_of_mem hi]; omega)]
    | fork l r =>
      rw [fork_mem, fits_fork]
      constructor
      · rintro ⟨t, ht, hl, hr⟩
        have ⟨lt, rt⟩ := smaller_parts ht
        obtain ⟨sub, ne, comp⟩ := Finset.mem_filter.mp ht
        exact ⟨t, Finset.mem_powerset.mp sub, ne, comp, (ih (by omega : t.card ≤ d)).mp hl,
          (ih (by omega : (s \ t).card ≤ d)).mp hr⟩
      · rintro ⟨t, sub, ne, comp, hl, hr⟩
        have ht : t ∈ parts s := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,ne,comp⟩
        have ⟨lt,rt⟩ := smaller_parts ht
        exact ⟨t,ht,(ih (by omega : t.card ≤ d)).mpr hl,(ih (by omega : (s \ t).card ≤ d)).mpr hr⟩

/-- Arithmetic recurrence for the polynomial of ordered components, evaluated at `x`.
Unlike enumerating the trees, this traverses only mark subsets. -/
def tally {R : Type*} [CommSemiring R] (x : R) (ban : M → M → Bool) : ℕ → Finset M → R
  | 0, _ => 0
  | d+1, s => ((s.filter fun i => s = {i}).card : R) +
      (∑ i ∈ s.filter (fun i => ∀ j ∈ s.erase i, ban i j = false), tally x ban d (s.erase i)) +
      ∑ t ∈ parts s, x * (tally x ban d t * tally x ban d (s \ t))

open Classical in
private theorem split_disjoint {ban : M → M → Prop} {s : Finset M} (d : ℕ) (hs : s.card ≤ d + 1) :
    (parts s : Set (Finset M)).PairwiseDisjoint fun t =>
      ((enumerate ban d t) ×ˢ (enumerate ban d (s \ t))).image (fun lr => Core.fork lr.1 lr.2) := by
  classical
  intro t ht u hu ne
  apply Finset.disjoint_left.mpr
  rintro c hc hc'
  obtain ⟨⟨l,r⟩,lr,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨⟨l',r'⟩,lr',eq⟩ := Finset.mem_image.mp hc'
  cases eq
  have tl := (smaller_parts ht).1
  have ul := (smaller_parts hu).1
  have ft := enumerate_correct (by omega : t.card ≤ d) |>.mp (Finset.mem_product.mp lr).1
  have fu := enumerate_correct (by omega : u.card ≤ d) |>.mp (Finset.mem_product.mp lr').1
  exact ne (ft.2.1.symm.trans fu.2.1)

omit [DecidableEq M] in
open Classical in
private theorem weighted_split {R : Type*} [CommSemiring R] (x : R) (L T : Finset (Core M)) :
    (∑ c ∈ (L ×ˢ T).image (fun lr => Core.fork lr.1 lr.2), x ^ branches c) =
      x * ((∑ l ∈ L, x ^ branches l) * ∑ r ∈ T, x ^ branches r) := by
  classical
  rw [Finset.sum_image (by rintro ⟨l,r⟩ _ ⟨l',r'⟩ _ eq; cases eq; rfl), Finset.sum_product]
  simp only [branches, pow_succ, pow_add, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := T) (t := L)]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- The weighted sum of the actual finite set is exactly the computed recurrence. -/
theorem tally_correct {R : Type*} [CommSemiring R] (x : R) (ban : M → M → Bool) (d : ℕ)
    (s : Finset M) (bound : s.card ≤ d) :
    (∑ c ∈ enumerate (fun i j => ban i j = true) d s, x ^ branches c) = tally x ban d s := by
  classical
  induction d generalizing s with
  | zero => simp [enumerate, tally]
  | succ d ih =>
    let E := enumerate (fun i j => ban i j = true) d
    let A := s.filter (fun i => s = {i})
    let B := s.filter (fun i => ∀ j ∈ s.erase i, ¬ ban i j = true)
    let L : Finset (Core M) := A.image Core.tip
    let U : Finset (Core M) := B.biUnion (fun i => (E (s.erase i)).image (Core.mark i))
    let F : Finset (Core M) := (parts s).biUnion (fun t =>
      (E t ×ˢ E (s \ t)).image (fun lr => Core.fork lr.1 lr.2))
    have dis₁ : Disjoint L U := by simp [L,U,Finset.disjoint_left,Finset.mem_image]
    have dis₂ : Disjoint (L ∪ U) F := by
      simp [L,U,F,Finset.disjoint_left,Finset.mem_image]
      grind
    have expand_eq : enumerate (fun i j => ban i j = true) (d+1) s = (L ∪ U) ∪ F := by
      ext c; simp [enumerate,L,U,F,A,B,E]
    rw [expand_eq]
    rw [Finset.sum_union dis₂, Finset.sum_union dis₁]
    have leaf : (∑ c ∈ L, x ^ branches c) = (A.card : R) := by
      rw [show L = A.image Core.tip from rfl, Finset.sum_image (by simp [Set.InjOn])]
      simp [branches]
    have unary : (∑ c ∈ U, x ^ branches c) = ∑ i ∈ B, tally x ban d (s.erase i) := by
      rw [show U = _ from rfl, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_image (by simp [Set.InjOn])]
        have mem := (Finset.mem_filter.mp hi).1
        exact ih _ (by rw [Finset.card_erase_of_mem mem]; omega)
      · intro i hi j hj ne
        simp [Finset.disjoint_left,Finset.mem_image,Ne.symm ne]
    have split : (∑ c ∈ F, x ^ branches c) =
        ∑ t ∈ parts s, x * (tally x ban d t * tally x ban d (s \ t)) := by
      change (∑ c ∈ (parts s).biUnion _, _) = _
      rw [Finset.sum_biUnion (split_disjoint d bound)]
      apply Finset.sum_congr rfl
      intro t ht
      rw [weighted_split]
      have ⟨lt,rt⟩ := smaller_parts ht
      rw [← ih t (by omega), ← ih (s \ t) (by omega)]
    rw [leaf,unary,split]
    simp [tally,A,B]

/-- Empty components have no marks. -/
def componentNames : Option (Core M) → List M
  | none => []
  | some t => names t

/-- Empty components have no splits. -/
def componentBranches : Option (Core M) → ℕ
  | none => 0
  | some t => branches t

/-- The signature of an optional, undecorated core. -/
def sig : Option (Core M) → Signature M
  | none => ⟨fun _ => False, fun _ _ => False⟩
  | some t => t.signature

omit [DecidableEq M] in
/-- Membership of a parent name is intrinsic to the undecorated core. -/
theorem sig_occurs {c : Option (Core M)} {i : M} : (sig c).occurs i ↔ i ∈ componentNames c := by
  cases c with
  | none => simp [sig,componentNames]
  | some t => exact occurs_iff_mem

/-- Include exactly one empty tree on the empty mark set. -/
noncomputable def options (ban : M → M → Bool) (s : Finset M) : Finset (Option (Core M)) := by
  classical
  exact if s = ∅ then {none} else (enumerate (fun i j => ban i j = true) s.card s).map ⟨some,
    Option.some_injective _⟩

/-- Exact intrinsic interpretation of the optional-component enumerator. -/
theorem mem_options {ban : M → M → Bool} {s : Finset M} {c : Option (Core M)} :
    c ∈ options ban s ↔ (componentNames c).Nodup ∧ (componentNames c).toFinset = s ∧
      ∀ a b, (sig c).before a b → ban a b = false := by
  classical
  cases c with
  | none =>
    by_cases e : s = ∅
    · subst s; simp [options,componentNames,sig]
    · simp [options,componentNames,sig,e,Ne.symm e]
  | some t =>
    by_cases e : s = ∅
    · subst s
      have ne := Finset.nonempty_iff_ne_empty.mp (names_nonempty t)
      simp [options, componentNames, ne]
    · simp only [options, ite_eq_right e, Finset.mem_map, Function.Embedding.coeFn_mk,
        Option.some.injEq, exists_eq_right, enumerate_correct (le_refl s.card)]
      simp [Fits, componentNames, sig]

/-- The optional-component polynomial. -/
def componentValue {R : Type*} [CommSemiring R] (x : R) (ban : M → M → Bool) (s : Finset M) : R :=
  if s = ∅ then 1 else tally x ban s.card s

/-- The computed value counts the actual optional core set with its split multiplicities. -/
theorem options_value {R : Type*} [CommSemiring R] (x : R) (ban : M → M → Bool) (s : Finset M) :
    (∑ t ∈ options ban s, x ^ componentBranches t) = componentValue x ban s := by
  classical
  by_cases e : s = ∅
  · simp [options,componentValue,e,componentBranches]
  · simp only [options,componentValue,ite_eq_right e,Finset.sum_map,Function.Embedding.coeFn_mk,
      componentBranches,tally_correct x ban s.card s (le_refl s.card)]

end NormalCoreCensus

namespace NormalForestCensus
open Relation NormalPruning NormalCoreCensus NormalExtraction

/-- An ordered parent name. -/
abbrev Mark (k : ℕ) := Fin k × Fin 2
/-- The root component or one of the reticulation components. -/
abbrev Slot (k : ℕ) := Option (Fin k)
/-- One reduced component at each slot. -/
abbrev Forest (k : ℕ) := Slot k → Option (Core (Mark k))
/-- Assignment of parent marks to components. -/
abbrev Owner (k : ℕ) := Mark k → Slot k

variable {k : ℕ}

/-- Opposite parent of the same reticulation. -/
def twin (a : Mark k) : Mark k := (a.1, a.2+1)

/-- Direct component jump followed by travel to a mark inside that component. -/
def dep (o : Owner k) (a b : Mark k) : Bool := decide (o b = some a.1)

/-- Marks of the component `j`. -/
def assigned (o : Owner k) (j : Slot k) := Finset.univ.filter fun a => o a = j

/-- Incomparable parent pairs exclude exactly these strict within-component ancestor pairs. -/
def forbidden (o : Owner k) (a i : Mark k) : Bool :=
  decide (i = twin a ∨ twin a ∈ NormalReach.row (dep o) i)

/-- Owner assignments without cycles or a shortcut from the mark's own jump. -/
def coherent (o : Owner k) : Bool := decide (∀ a : Mark k,
  a ∉ NormalReach.row (dep o) a ∧ twin a ∉ NormalReach.row (dep o) a)

/-- Independent structural predicate on an undecorated core family. -/
def Admissible (f : Forest k) : Prop :=
  (∀ j, (componentNames (f j)).Nodup) ∧ (∀ m, ∃! j, (sig (f j)).occurs m) ∧
  (∀ i, ¬ TransGen (fun a b : Mark k => (sig (f (some a.1))).occurs b) i i) ∧
  ∀ a, ¬ coreBetween (fun j => sig (f j)) a (twin a)

private abbrev Owns (o : Owner k) (f : Forest k) := ∀ j m, (sig (f j)).occurs m ↔ o m = j

private theorem path_test {o : Owner k} {f : Forest k} (own : Owns o f) {a b : Mark k} :
    coreBetween (fun j => sig (f j)) a b ↔ (∃ j, (sig (f j)).before a b) ∨
      ∃ i, (a = i ∨ ∃ j, (sig (f j)).before a i) ∧ b ∈ NormalReach.row (dep o) i := by
  have hop (i j : Mark k) : (sig (f (some i.1))).occurs j ↔ dep o i j = true := by
    simp only [dep,decide_eq_true_eq,own]
  simp only [coreBetween,hop,NormalReach.mem_row,TransGen.tail'_iff]
  grind

private theorem localization {o : Owner k} {f : Forest k} (own : Owns o f) :
    ((∀ i, ¬ TransGen (fun a b : Mark k => (sig (f (some a.1))).occurs b) i i) ∧
      ∀ a, ¬ coreBetween (fun j => sig (f j)) a (twin a)) ↔
    coherent o = true ∧ ∀ j a i, (sig (f j)).before a i → forbidden o a i = false := by
  have dag : (∀ i, ¬ TransGen (fun a b : Mark k => (sig (f (some a.1))).occurs b) i i) ↔
      ∀ i, i ∉ NormalReach.row (dep o) i := by
    simp only [NormalReach.mem_row,dep,decide_eq_true_eq,own]
  simp only [dag,path_test own,coherent,forbidden,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨acy,sep⟩
    refine ⟨fun a => ⟨acy a, fun path => sep a (.inr ⟨a,.inl rfl,path⟩)⟩, ?_⟩
    rintro j a i anc (rfl | path)
    · exact sep a (.inl ⟨j,anc⟩)
    · exact sep a (.inr ⟨i,.inr ⟨j,anc⟩,path⟩)
  · rintro ⟨acy,within⟩
    refine ⟨fun a => (acy a).1, ?_⟩
    rintro a (⟨j,anc⟩ | ⟨i,eq | ⟨j,anc⟩,path⟩)
    · exact within j a _ anc (.inl rfl)
    · exact (acy a).2 (eq ▸ path)
    · exact within j a i anc (.inr path)

/-- Enumerate core forests with a fixed incidence assignment using a product of component sets. -/
noncomputable def family (o : Owner k) : Finset (Forest k) :=
  Fintype.piFinset fun j => options (forbidden o) (assigned o j)

private theorem owns_of_family {o : Owner k} {f : Forest k} (mem : f ∈ family o) : Owns o f := by
  intro j m
  have eq := (mem_options.mp (Fintype.mem_piFinset.mp mem j)).2.1
  rw [sig_occurs, ← List.mem_toFinset, eq]
  simp [assigned]

/-- The finite set includes only assignments passing the component cycle tests. -/
noncomputable def allCores (k : ℕ) : Finset (Forest k) := by
  classical
  exact (Finset.univ.filter fun o : Owner k => coherent o = true).biUnion family

/-- The finite census has neither missing shapes nor spurious ones. -/
theorem mem_allCores {f : Forest k} : f ∈ allCores k ↔ Admissible f := by
  classical
  constructor
  · intro mem
    obtain ⟨o,ho,hf⟩ := Finset.mem_biUnion.mp mem
    have own := owns_of_family hf
    have localFits := fun j => mem_options.mp (Fintype.mem_piFinset.mp hf j)
    refine ⟨fun j => (localFits j).1, fun m => ⟨o m,(own _ _).mpr rfl, ?_⟩,
      (localization own).mpr ⟨(Finset.mem_filter.mp ho).2, fun j => (localFits j).2.2⟩⟩
    exact fun j hj => ((own j m).mp hj).symm
  · rintro ⟨nd,each,acy,sep⟩
    let o : Owner k := fun m => Classical.choose (each m).exists
    have own : Owns o f := fun j m => ⟨fun hj => (each m).unique
      (Classical.choose_spec (each m).exists) hj,
        fun eq => eq ▸ Classical.choose_spec (each m).exists⟩
    obtain ⟨co,allowed⟩ := (localization own).mp ⟨acy,sep⟩
    refine Finset.mem_biUnion.mpr ⟨o,Finset.mem_filter.mpr ⟨Finset.mem_univ _,co⟩,
      Fintype.mem_piFinset.mpr fun j => mem_options.mpr ⟨nd j,?_,allowed j⟩⟩
    ext m
    simp only [List.mem_toFinset,← sig_occurs,own,assigned,Finset.mem_filter,Finset.mem_univ,
      true_and]

/-- Executable weighted census of all ordered reduced forests. -/
def weight {R : Type*} [CommSemiring R] (x : R) (k : ℕ) : R :=
  ∑ o : Owner k, if coherent o then ∏ j, componentValue x (forbidden o) (assigned o j) else 0

/-- The weight recurrence counts actual admissible labelled-mark cores by total split count. -/
theorem weight_correct {R : Type*} [CommSemiring R] (x : R) (k : ℕ) :
    ∑ f ∈ allCores k, x ^ (∑ j, componentBranches (f j)) = weight x k := by
  classical
  rw [allCores,Finset.sum_biUnion]
  · rw [weight, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun o ho => ?_
    simp_rw [← options_value, Finset.prod_univ_sum, Finset.prod_pow_eq_pow_sum]
    rfl
  · intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro f fa fb
    apply ne
    funext m
    exact (owns_of_family fb _ m).mp ((owns_of_family fa _ m).mpr rfl) |>.symm

end NormalForestCensus

end Domains.Biology.Phylogenetics.FewReticulation
