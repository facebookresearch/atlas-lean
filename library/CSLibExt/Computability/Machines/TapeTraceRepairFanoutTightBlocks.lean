/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Atomic address corrections under signed displacement bounds -/

@[expose] public section
namespace TraceFanout
open Finset Relation
variable {I : Type*}

/-- **A tape reading must use an allowed address and respect every posted displacement cap.**
At each named clock the allowed integer addresses may have holes. A directed observation
bounds the later-listed endpoint's address minus the first endpoint's address by a signed
integer. Direction here belongs to the observation, not necessarily to the order of time.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies integer tape addresses. The constrained log is local. Defined here. -/
def fits (A : I → Set ℤ) (E : I → I → Prop) (c : I → I → ℤ) (x : I → ℤ) :=
  (∀ i, x i ∈ A i) ∧ ∀ i j, E i j → x j ≤ x i + c i j

/-- **A tight block contains the clocks mutually reachable along saturated observations.**
Use one reference address at each of finitely many clocks. Keep a directed observation only
if its signed displacement cap is attained at the reference. The block at a clock consists
of all clocks reachable from it and able to reach it, counting the empty path in both tests.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape positions. The reference tight block is local. Defined here. -/
noncomputable def block [Fintype I] (E : I → I → Prop) (c : I → I → ℤ) (x : I → ℤ)
    (i : I) : Finset I := by
  classical
  let r:=fun a b => E a b ∧ x b = x a + c a b
  exact univ.filter (fun j => ReflTransGen r i j ∧ ReflTransGen r j i)

/-- **An upward edit moves a nonempty bounded batch by one cell and keeps both logs feasible.**
A batch is a finite set of at most the prescribed number of named readings. Its addresses
rise by exactly one, and all other readings stay in place. Both the old and new log obey the
same allowed-address sets and signed observation caps. A downward edit is its reverse.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies unit head moves. The simultaneous correction rule is local. Defined here. -/
def up (A : I → Set ℤ) (E : I → I → Prop) (c : I → I → ℤ) (B : ℕ) (x y : I → ℤ) :=
  fits A E c x ∧ fits A E c y ∧ ∃ S : Finset I, S.Nonempty ∧ S.card ≤ B ∧
    ∀ i, (i ∈ S → y i = x i + 1) ∧ (i ∉ S → y i = x i)

private abbrev tight (E : I → I → Prop) (c : I → I → ℤ) (x : I → ℤ) :=
  fun i j => E i j ∧ x j = x i + c i j

private theorem slope {A E c} {x z : I → ℤ} (valid : fits A E c z) {i j}
    (h : ReflTransGen (tight E c x) i j) : z j - x j ≤ z i - x i := by
  induction h with
  | refl => rfl
  | tail _ e ih => obtain ⟨edge,eq⟩:=e; have le:=valid.2 _ _ edge; omega

private theorem transport {A E c} {x z : I → ℤ} (valid : fits A E c z) {i j}
    (h : ReflTransGen (tight E c x) i j) (same : z j - x j = z i - x i) :
    ReflTransGen (tight E c z) i j := by
  induction h with
  | refl => exact .refl
  | tail path e ih =>
    obtain ⟨edge,eq⟩:=e; have old:=slope valid path; have bound:=valid.2 _ _ edge
    exact (ih (by omega)).tail ⟨edge,by omega⟩

private theorem tied [Fintype I] {A E c} {x z : I → ℤ} (valid : fits A E c z) {i j}
    (h : j ∈ block E c x i) : z j - x j = z i - x i := by
  classical
  obtain ⟨a,b⟩:= (mem_filter.mp h).2
  exact le_antisymm (slope valid a) (slope valid b)

private theorem transferBlock [Fintype I] {A E c} {x z : I → ℤ} (valid : fits A E c z) (i : I) :
    block E c x i ⊆ block E c z i := by
  classical
  intro j h; obtain ⟨a,b⟩:=(mem_filter.mp h).2; have eq:=tied valid h
  exact mem_filter.mpr ⟨mem_univ _,transport valid a eq,transport valid b eq.symm⟩

private theorem ascend [Fintype I] (A : I → Set ℤ) (E : I → I → Prop) (c : I → I → ℤ)
    (B : ℕ) (ref start goal : I → ℤ) (reference : fits A E c ref) (beginning : fits A E c start)
    (finish : fits A E c goal) (ordered : ∀ i, start i ≤ goal i)
    (allow : ∀ i t, start i ≤ t → t ≤ goal i → t ∈ A i)
    (width : ∀ i, start i < goal i → (block E c ref i).card ≤ B) :
    ReflTransGen (up A E c B) start goal := by
  classical
  have solve (f : I → ℤ) (legal : fits A E c f) (lo : ∀ i, start i ≤ f i)
      (hi : ∀ i, f i ≤ goal i) : ReflTransGen (up A E c B) f goal := by
    generalize size : (∑ i, (goal i - f i).toNat) = n
    induction n using Nat.strong_induction_on generalizing f with
    | ind n ih =>
      by_cases done' : f = goal; · subst f; exact .refl
      let live:=univ.filter (fun i => f i < goal i)
      have has : live.Nonempty := by
        by_contra! empty; apply done'; funext i; have h:=hi i
        have notMem : i ∉ live := by rw [empty]; simp
        simp only [live,mem_filter,mem_univ,true_and] at notMem; omega
      let before:=fun i => univ.filter (fun j => ReflTransGen (tight E c f) j i)
      obtain ⟨i,active,minimal⟩:=exists_min_image live (fun i => (before i).card) has
      have pos : f i < goal i := (mem_filter.mp active).2
      let S:=before i
      have own : i ∈ S := mem_filter.mpr ⟨mem_univ _,.refl⟩
      have sat j (jS : j ∈ S) : f j < goal j := by
        have p:=slope finish (mem_filter.mp jS).2; omega
      have closed {a b} (e : tight E c f a b) (mem : b ∈ S) : a ∈ S :=
        mem_filter.mpr ⟨mem_univ _,ReflTransGen.head e (mem_filter.mp mem).2⟩
      have one : S ⊆ block E c f i := by
        intro j jS; have path:=(mem_filter.mp jS).2
        have sub : before j ⊆ S := fun k hk =>
          mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans path⟩
        have card:=minimal j (mem_filter.mpr ⟨mem_univ _,sat j jS⟩)
        have eq:=eq_of_subset_of_card_le sub card
        have ij : i ∈ before j := eq ▸ own
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ij).2,path⟩
      let g:=fun j => f j + (if j ∈ S then 1 else 0)
      have forward j : f j ≤ g j := by dsimp only [g]; split_ifs <;> omega
      have upper j : g j ≤ goal j := by
        by_cases m : j ∈ S
        · have h:=sat j m; simp only [g,m,↓reduceIte]; omega
        · simpa [g,m] using hi j
      have good : fits A E c g := by
        refine ⟨fun j => allow j _ ((lo j).trans (forward j)) (upper j),?_⟩
        intro a b h; have bound:=legal.2 a b h
        by_cases am : a ∈ S <;> by_cases bm : b ∈ S <;> simp only [g,am,bm,↓reduceIte] <;>
          first | omega | have ne : f b ≠ f a + c a b := fun eq => am (closed ⟨h,eq⟩ bm); omega
      have next : up A E c B f g := by
        refine ⟨legal,good,S,⟨i,own⟩,?_,fun j => ⟨fun h => by simp [g,h],fun h => by simp [g,h]⟩⟩
        exact (card_le_card (one.trans (transferBlock reference i))).trans
          (width i ((lo i).trans_lt pos))
      have strict : f i < g i := by simp [g,own]
      have less : (∑ j, (goal j - g j).toNat) < n := by
        rw [←size]; apply sum_lt_sum (fun j _ => Int.toNat_le_toNat (by have:=forward j; omega))
        refine ⟨i,mem_univ _,?_⟩; have low:=upper i; omega
      exact .head next (ih _ less g good (fun j => (lo j).trans (forward j)) upper rfl)
  exact solve start beginning (fun _ => le_rfl) ordered

/-- **Tight blocks and address holes exactly determine the simultaneous edit width.**
On a finite set of clocks take two integer address logs satisfying the same possibly holed
address sets and the same directed signed displacement caps. Upward or downward corrections
may move at most $B$ readings by one cell at a time. A feasible repair path exists precisely
when every intermediate integer address between the two logs is allowed at each clock and
every reference tight block whose address changes has at most $B$ clocks. Under these tests
both logs are reached from their pointwise minimum by upward corrections alone: reverse the
first ascent and take the second to avoid any wasted coordinate motion.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. The tight-block repair characterization is local. Proved here. -/
theorem repair [Fintype I] (A : I → Set ℤ) (E : I → I → Prop) (c : I → I → ℤ) (B : ℕ)
    (x y : I → ℤ) (hx : fits A E c x) (hy : fits A E c y) :
    let U:=up A E c B
    let good:= (∀ i t, min (x i) (y i) ≤ t → t ≤ max (x i) (y i) → t ∈ A i) ∧
      ∀ i, x i ≠ y i → (block E c x i).card ≤ B
    (ReflTransGen (fun a b => U a b ∨ U b a) x y ↔ good) ∧
      (good → ReflTransGen U (fun i => min (x i) (y i)) x ∧
        ReflTransGen U (fun i => min (x i) (y i)) y) := by
  classical
  intro U good
  let low:=fun i => min (x i) (y i)
  have base : fits A E c low := by
    constructor
    · intro i; dsimp only [low]; rcases min_choice (x i) (y i) with e|e <;>
        rw [e] <;> first | exact hx.1 i | exact hy.1 i
    · intro i j e; have a:=hx.2 i j e; have b:=hy.2 i j e; dsimp only [low]; omega
  have routes (G : good) : ReflTransGen U low x ∧ ReflTransGen U low y := by
    constructor <;> apply ascend A E c B x _ _ hx base
    · exact hx
    · exact fun i => min_le_left ..
    · intro i t l h; exact G.1 i t l (h.trans (le_max_left ..))
    · intro i h; apply G.2 i; dsimp only [low] at h; omega
    · exact hy
    · exact fun i => min_le_right ..
    · intro i t l h; exact G.1 i t l (h.trans (le_max_right ..))
    · intro i h; apply G.2 i; dsimp only [low] at h; omega
  refine ⟨⟨?_,?_⟩,routes⟩
  · intro path; dsimp only [good]
    clear routes base low good hy
    induction path with
    | refl =>
      refine ⟨?_,fun _ ne => (ne rfl).elim⟩
      intro i t lo hi; have e : t = x i := by omega
      rw [e]; exact hx.1 i
    | @tail f g _ step ih =>
      have endpoints {p q} (st : U p q) : fits A E c p ∧ fits A E c q := ⟨st.1,st.2.1⟩
      have valid : fits A E c g := step.elim (fun e => (endpoints e).2) (fun e => (endpoints e).1)
      constructor
      · intro i t l h
        by_cases atEnd : t = g i; · exact atEnd ▸ valid.1 i
        have diff {p q} (st : U p q) : p i ≤ q i ∧ q i ≤ p i + 1 := by
          obtain ⟨S,_,_,m⟩:=st.2.2; by_cases s : i ∈ S <;> specialize m i <;> grind
        rcases step with e|e <;> have b:=diff e <;> apply ih.1 i t <;> omega
      · intro i ne; by_cases same : f i = x i
        · have cost {p q} (st : U p q) (neq : p i ≠ q i) : (block E c x i).card ≤ B := by
            obtain ⟨S,_,card,m⟩:=st.2.2; apply le_trans (card_le_card _) card
            intro j hj; have a:=tied st.1 hj; have b:=tied st.2.1 hj
            by_contra no; have eq:=(m j).2 no; omega
          rcases step with e|e <;> apply cost e <;> omega
        · exact ih.2 i (Ne.symm same)
  · intro G; obtain ⟨a,b⟩:=routes G
    have inv {u v} (p : ReflTransGen U u v) : ReflTransGen (fun a b => U a b ∨ U b a) v u := by
      induction p with | refl => exact .refl | tail _ e ih => exact .head (Or.inr e) ih
    exact (inv a).trans (ReflTransGen.mono (fun _ _ e => Or.inl e) _ _ b)


/-- **A one-cell correction may require moving every recorded clock together.**
On a nonempty finite roster, prescribe arbitrary integer reference addresses. Every ordered
pair has the reference signed displacement as its cap, and every integer address is allowed.
The target translates the whole log by one. A feasible sequence of unit edits exists exactly
when the allowed batch width covers the full roster, regardless of how many steps are offered.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, integer tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies integer head motion. The all-clock repair obstruction is local. Proved here. -/
theorem locked [Fintype I] [Nonempty I] (x : I → ℤ) (B : ℕ) :
    let A:=fun _ : I => (Set.univ : Set ℤ)
    let E:=fun _ _ : I => True
    let c:=fun i j => x j - x i
    let U:=up A E c B
    ReflTransGen (fun f g => U f g ∨ U g f) x (fun i => x i + 1) ↔ Fintype.card I ≤ B := by
  classical
  intro A E c U; let y:=fun i => x i + 1
  have init : fits A E c x := ⟨fun _ => Set.mem_univ _,fun _ _ _ => by dsimp [c]; omega⟩
  have final' : fits A E c y := ⟨fun _ => Set.mem_univ _,fun _ _ _ => by dsimp [y,c]; omega⟩
  have all (i : I) : block E c x i = univ := by
    apply eq_univ_of_forall; intro j; apply mem_filter.mpr
    exact ⟨mem_univ _,.single ⟨trivial,by dsimp [c]; omega⟩,.single ⟨trivial,by dsimp [c]; omega⟩⟩
  rw [(repair A E c B x y init final').1]; constructor
  · intro h; let i:=Classical.choice (inferInstance : Nonempty I)
    simpa only [all,card_univ] using h.2 i (by dsimp [y]; omega)
  · intro enough; exact ⟨fun _ _ _ _ => Set.mem_univ _,fun i _ => by simpa [all] using enough⟩

end TraceFanout
