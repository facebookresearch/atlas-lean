/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.EvenStars
import Mathlib.Tactic

/-!
# Stars with an even number of leaves: a halting machine with counting

A machine with counting bound two and halting acceptance decides, under strong fairness, the stars
with an even number of leaves.

The center counts the leaves modulo two, one at a time. While it is `opened`, leaves raise and lower
their hands. It then becomes `closed` and looks at the raised hands: if there is exactly one, it
changes the parity and has this leaf counted (`confirm`); otherwise it opens again. Strong fairness
brings about that an uncounted leaf is at some time the only one with a raised hand, so all leaves
are counted in the end; the center sees this and gives its verdict. On a graph that is not a star,
some vertex notices at its first move that its neighbors violate the shape of a star, and no center
ever sees all its neighbors counted.

## Main results

* `evenStars_mem`: the upper bound.
-/

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

/-- The states of the machine that counts the leaves of a star modulo two. A leaf is `idle`, or has
`raised` its hand, or has been `counted`. The center remembers whether the number of counted leaves
is even; it is `opened` to raised hands, or `closed`, or it confirms the only raised hand, or it has
reached a verdict. A vertex that sees a violation of the shape of a star is `bad`. -/
inductive StarState
  | idle
  | raised
  | counted
  | opened (p : Bool)
  | closed (p : Bool)
  | confirm (p : Bool)
  | verdict (p : Bool)
  | bad

namespace StarState

/-- The states of leaves. -/
def IsLeaf : StarState → Prop
  | idle | raised | counted => True
  | _ => False

/-- The states of centers. -/
def IsCenter : StarState → Prop
  | opened _ | closed _ | confirm _ | verdict _ => True
  | _ => False

/-- The states of a center that is open to raised hands. -/
def IsOpened : StarState → Prop
  | opened _ => True
  | _ => False

/-- The states of a center that confirms the only raised hand. -/
def IsConfirm : StarState → Prop
  | confirm _ => True
  | _ => False

open Classical in
/-- The move of a leaf in the state `y` next to a center in the state `x`. -/
noncomputable def leafNext (x y : StarState) : StarState :=
  match y with
  | idle => if x.IsOpened then raised else idle
  | raised => if x.IsOpened then idle else if x.IsConfirm then counted else raised
  | y => y

theorem leafNext_eq_counted_iff {x y : StarState} (hx : ∀ p, x = confirm p → y ≠ raised) :
    leafNext x y = counted ↔ y = counted := by
  cases x <;> cases y <;> simp_all [leafNext, IsOpened, IsConfirm]

theorem leafNext_active_iff {x y : StarState} (hx : ∀ p, x ≠ opened p) :
    leafNext x y = raised ∨ leafNext x y = counted ↔ y = raised ∨ y = counted := by
  cases x <;> cases y <;> simp_all [leafNext, IsOpened, IsConfirm]

theorem isLeaf_or_isCenter_or_eq_bad (x : StarState) : x.IsLeaf ∨ x.IsCenter ∨ x = bad := by
  cases x <;> simp [IsLeaf, IsCenter]

theorem IsCenter.ne {x : StarState} (hx : x.IsCenter) : x ≠ raised ∧ x ≠ counted := by
  constructor <;> rintro rfl <;> exact hx

end StarState

instance instFiniteStarState : Finite StarState :=
  Finite.of_injective
    (fun x : StarState => match x with
      | StarState.idle => ((0 : Fin 8), false)
      | StarState.raised => (1, false)
      | StarState.counted => (2, false)
      | StarState.opened p => (3, p)
      | StarState.closed p => (4, p)
      | StarState.confirm p => (5, p)
      | StarState.verdict p => (6, p)
      | StarState.bad => (7, false))
    fun x y h => by cases x <;> cases y <;> simp_all

open StarState

open Classical in
/-- The machine that counts the leaves of a star modulo two. -/
noncomputable abbrev starMachine : DistMachine Bool where
  Q := StarState
  finite := inferInstance
  β := 2
  βpos := by norm_num
  init l := if l then opened true else idle
  trans x N := match x with
    | idle =>
      if (pushCount (fun _ => ()) N () : ℕ) = 1 ∧ Sees N IsCenter then
        if Sees N IsOpened then raised else idle
      else bad
    | raised => if Sees N IsOpened then idle else if Sees N IsConfirm then counted else raised
    | counted => counted
    | opened p =>
      if Sees N (fun y => ¬ y.IsLeaf) then bad
      else if Sees N (fun y => y ≠ counted) then closed p else verdict p
    | closed p => if (N raised : ℕ) = 1 then confirm (!p) else opened p
    | confirm p => if Sees N (fun y => y = raised) then confirm p else opened p
    | verdict p => verdict p
    | bad => bad
  accept := ∅
  reject := ∅
  disjoint := disjoint_bot_left

section

variable {G : LabeledGraph Bool} {C : G.graph.V → StarState} {S : Set G.graph.V} {v : G.graph.V}

open Classical in
/-- The move of the machine at the vertex `v`, in terms of the graph. -/
noncomputable def starNext (G : LabeledGraph Bool) (C : G.graph.V → StarState) (v : G.graph.V) :
    StarState :=
  match C v with
  | idle =>
    if numNeighbors G v = 1 ∧ ∃ w, G.graph.G.Adj v w ∧ (C w).IsCenter then
      if ∃ w, G.graph.G.Adj v w ∧ (C w).IsOpened then raised else idle
    else bad
  | raised =>
    if ∃ w, G.graph.G.Adj v w ∧ (C w).IsOpened then idle
    else if ∃ w, G.graph.G.Adj v w ∧ (C w).IsConfirm then counted else raised
  | counted => counted
  | opened p =>
    if ∃ w, G.graph.G.Adj v w ∧ ¬ (C w).IsLeaf then bad
    else if ∃ w, G.graph.G.Adj v w ∧ C w ≠ counted then closed p else verdict p
  | closed p =>
    if Set.ncard {w | G.graph.G.Adj v w ∧ C w = raised} = 1 then confirm (!p) else opened p
  | confirm p => if ∃ w, G.graph.G.Adj v w ∧ C w = raised then confirm p else opened p
  | verdict p => verdict p
  | bad => bad

theorem star_step_mem (hv : v ∈ S) : step starMachine G C S v = starNext G C v := by
  classical
  have hs : ∀ P : StarState → Prop, Sees (neighborCount starMachine G C v) P ↔
      ∃ w, G.graph.G.Adj v w ∧ P (C w) := fun P => sees_iff
  have h1 : (pushCount (fun _ => ()) (neighborCount starMachine G C v) () : ℕ) = 1 ↔
      numNeighbors G v = 1 := by
    rw [pushCount_neighborCount starMachine (D := fun _ => ()) (fun _ _ => rfl)]
    simp only [and_true]
    change min (numNeighbors G v) 2 = 1 ↔ _
    omega
  have h2 : (neighborCount starMachine G C v raised : ℕ) = 1 ↔
      Set.ncard {w | G.graph.G.Adj v w ∧ C w = raised} = 1 := by
    change min (Set.ncard {w | G.graph.G.Adj v w ∧ C w = raised}) 2 = 1 ↔ _
    omega
  rw [step_of_mem hv, starNext]
  cases C v <;> simp only [hs, h2]
  exact ite_congr (propext (and_congr_left' h1)) (fun _ => rfl) fun _ => rfl

/-! ## Invariants on arbitrary graphs -/

/-- A vertex labeled `true` all of whose neighbors are labeled `false` and have no other
neighbor is the center of a star. -/
theorem isStar_of_forall (hv : G.labeling v = true)
    (h : ∀ w, G.graph.G.Adj v w → G.labeling w = false ∧ numNeighbors G w = 1) : IsStar G v := by
  have hall : ({w | w = v ∨ G.graph.G.Adj v w} : Set G.graph.V) = Set.univ := by
    by_contra hK
    obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 hK
    obtain ⟨y, hy, x, hx, hyx⟩ := G.connected.preconnected.exists_adj_of_mem_of_notMem
      (s := {w | w = v ∨ G.graph.G.Adj v w}) (Or.inl rfl) hz
    rcases hy with rfl | hy
    · exact hx (Or.inr hyx)
    · exact hx (Or.inl (eq_of_numNeighbors_eq_one (h y hy).2 hyx hy.symm))
  refine ⟨hv, fun w hw => ?_⟩
  have hvw : G.graph.G.Adj v w := by
    have : w ∈ {w | w = v ∨ G.graph.G.Adj v w} := hall ▸ Set.mem_univ w
    exact this.resolve_left hw
  refine ⟨(h w hvw).1, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · exact eq_of_numNeighbors_eq_one (h w hvw).2 hu hvw.symm
  · rintro rfl; exact hvw.symm

theorem IsStar.numNeighbors_eq {c : G.graph.V} (h : IsStar G c) (hv : v ≠ c) :
    numNeighbors G v = 1 := by
  have : {w | G.graph.G.Adj v w} = {c} := by
    ext w; exact (h.2 v hv).2 w
  rw [numNeighbors, this, Set.ncard_singleton]

/-- What the state of a vertex says about the graph. -/
structure StarInv (G : LabeledGraph Bool) (C : G.graph.V → StarState) (v : G.graph.V) :
    Prop where
  center : (C v).IsCenter → G.labeling v = true
  leaf : (C v).IsLeaf → G.labeling v = false
  good : C v = raised ∨ C v = counted → numNeighbors G v = 1
  bad : C v = StarState.bad → ¬ ∃ c, IsStar G c
  verdict : ∀ p, C v = StarState.verdict p → IsStar G v

theorem StarInv.isCenter (h : StarInv G C v) (hs : ∃ c, IsStar G c)
    (hv : G.labeling v = true) : (C v).IsCenter :=
  ((C v).isLeaf_or_isCenter_or_eq_bad.resolve_left fun hl => by
    simp [h.leaf hl] at hv).resolve_right fun hC => h.bad hC hs

theorem StarInv.isLeaf (h : StarInv G C v) (hs : ∃ c, IsStar G c)
    (hv : G.labeling v = false) : (C v).IsLeaf :=
  (C v).isLeaf_or_isCenter_or_eq_bad.resolve_right <| not_or.2
    ⟨fun hl => by simp [h.center hl] at hv, fun hC => h.bad hC hs⟩

theorem StarInv.of_leaf {x : StarState} (hx : C v = x) (hl : x.IsLeaf) (hv : G.labeling v = false)
    (hd : numNeighbors G v = 1) : StarInv G C v := by
  constructor <;> rw [hx] <;> cases x <;> simp_all [IsLeaf, IsCenter]

theorem StarInv.of_center {x : StarState} (hx : C v = x) (hc : x.IsCenter)
    (hs : ∀ p, x = StarState.verdict p → IsStar G v) (hv : G.labeling v = true) :
    StarInv G C v := by
  constructor <;> rw [hx] <;> cases x <;> simp_all [IsLeaf, IsCenter]

theorem StarInv.of_bad (hx : C v = StarState.bad) (hs : ¬ ∃ c, IsStar G c) : StarInv G C v := by
  constructor <;> rw [hx] <;> simp_all [IsLeaf, IsCenter]

theorem starInv_step (h : ∀ v, StarInv G C v) (S : Set G.graph.V) (v : G.graph.V) :
    StarInv G (step starMachine G C S) v := by
  classical
  by_cases hv : v ∈ S
  swap
  · have he : step starMachine G C S v = C v := step_of_notMem hv
    constructor <;> rw [he]
    exacts [(h v).center, (h v).leaf, (h v).good, (h v).bad, (h v).verdict]
  have he := star_step_mem (C := C) hv
  have hl : (C v).IsLeaf → G.labeling v = false := (h v).leaf
  have hc : (C v).IsCenter → G.labeling v = true := (h v).center
  rcases hC : C v with _ | _ | _ | p | p | p | p | _ <;> simp only [starNext, hC] at he hl hc
  · split_ifs at he with h1 h2
    · exact .of_leaf he trivial (hl trivial) h1.1
    · exact .of_leaf he trivial (hl trivial) h1.1
    · refine .of_bad he ?_
      rintro ⟨c, hc⟩
      have hvc : v ≠ c := by
        rintro rfl; exact absurd (hc.1.symm.trans (hl trivial)) (by simp)
      exact h1 ⟨hc.numNeighbors_eq hvc, c, ((hc.2 v hvc).2 c).2 rfl,
        (h c).isCenter ⟨c, hc⟩ hc.1⟩
  · split_ifs at he <;> exact .of_leaf he trivial (hl trivial) ((h v).good (Or.inl hC))
  · exact .of_leaf he trivial (hl trivial) ((h v).good (Or.inr hC))
  · split_ifs at he with h1 h2
    · refine .of_bad he ?_
      rintro ⟨c, hs⟩
      obtain ⟨w, hw, hw'⟩ := h1
      have hvc : v = c := by
        by_contra hvc
        exact absurd ((hs.2 v hvc).1.symm.trans (hc trivial)) (by simp)
      exact hw' ((h w).isLeaf ⟨c, hs⟩ (hs.2 w fun h => hw.ne (hvc.trans h.symm)).1)
    · exact .of_center he trivial (by simp) (hc trivial)
    · refine .of_center he trivial (fun _ _ => isStar_of_forall (hc trivial) fun w hw => ?_)
        (hc trivial)
      have hw' : C w = counted := by
        by_contra hne
        exact h2 ⟨w, hw, hne⟩
      exact ⟨(h w).leaf (by rw [hw']; trivial), (h w).good (Or.inr hw')⟩
  · split_ifs at he <;> exact .of_center he trivial (by simp) (hc trivial)
  · split_ifs at he <;> exact .of_center he trivial (by simp) (hc trivial)
  · exact .of_center he trivial (fun _ _ => (h v).verdict p hC) (hc trivial)
  · exact .of_bad he ((h v).bad hC)

theorem starInv_init (v : G.graph.V) : StarInv G (initConfig starMachine G) v := by
  have h : initConfig starMachine G v = if G.labeling v then opened true else idle := rfl
  cases hl : G.labeling v <;> rw [hl] at h
  · have h' : initConfig starMachine G v = idle := h
    constructor <;> rw [h'] <;> simp [IsCenter, hl]
  · have h' : initConfig starMachine G v = opened true := h
    constructor <;> rw [h'] <;> simp [IsLeaf, hl]

theorem starInv_reach {D E : G.graph.V → starMachine.Q}
    (hE : Reach SelectionMode.liberal starMachine G D E) (hD : ∀ v, StarInv G D v) :
    ∀ v, StarInv G E v := by
  induction hE with
  | refl => exact hD
  | tail _ h ih =>
    obtain ⟨S, -, rfl⟩ := h
    exact starInv_step ih S

/-! ## Steps on stars -/

section Star

variable {c : G.graph.V}

theorem IsStar.isCenter (hc : IsStar G c) (h : ∀ v, StarInv G C v) : (C c).IsCenter :=
  (h c).isCenter ⟨c, hc⟩ hc.1

theorem IsStar.isLeaf (hc : IsStar G c) (h : ∀ v, StarInv G C v) (hv : v ≠ c) : (C v).IsLeaf :=
  (h v).isLeaf ⟨c, hc⟩ (hc.2 v hv).1

theorem IsStar.adj_iff (hc : IsStar G c) : G.graph.G.Adj c v ↔ v ≠ c :=
  ⟨fun h => h.ne', fun h => (((hc.2 v h).2 c).2 rfl).symm⟩

open Classical in
/-- A leaf sees the center and nothing else. -/
theorem IsStar.step_leaf (hc : IsStar G c) (h : ∀ v, StarInv G C v) (S : Set G.graph.V)
    (hv : v ≠ c) :
    step starMachine G C S v = if v ∈ S then leafNext (C c) (C v) else C v := by
  by_cases hS : v ∈ S
  · have hex : ∀ P : StarState → Prop, (∃ w, G.graph.G.Adj v w ∧ P (C w)) ↔ P (C c) := fun P =>
      ⟨fun ⟨w, hw, hP⟩ => ((hc.2 v hv).2 w).1 hw ▸ hP, fun hP => ⟨c, (hc.2 v hv).2 c |>.2 rfl, hP⟩⟩
    have hl := hc.isLeaf h hv
    rw [star_step_mem hS, starNext, ite_eq_left hS]
    cases hC : C v <;> simp_all [IsLeaf, leafNext, hc.numNeighbors_eq hv, hc.isCenter h]
  · rw [step_of_notMem hS, ite_eq_right hS]

open Classical in
theorem IsStar.step_opened (hc : IsStar G c) (h : ∀ v, StarInv G C v) (hS : c ∈ S) {p : Bool}
    (hC : C c = opened p) :
    step starMachine G C S c = if ∃ v ≠ c, C v ≠ counted then closed p else verdict p := by
  rw [star_step_mem hS]
  simp only [starNext, hC, hc.adj_iff]
  rw [ite_eq_right]
  rintro ⟨w, hw, hw'⟩
  exact hw' (hc.isLeaf h hw)

/-- The raised hands seen by the center are all the raised hands. -/
theorem IsStar.raised_iff (hc : IsStar G c) (h : ∀ v, StarInv G C v) :
    G.graph.G.Adj c v ∧ C v = raised ↔ C v = raised := by
  refine and_iff_right_of_imp fun hv => hc.adj_iff.2 ?_
  rintro rfl
  have := hc.isCenter h
  rw [hv] at this
  exact this

open Classical in
theorem IsStar.step_closed (hc : IsStar G c) (h : ∀ v, StarInv G C v) (hS : c ∈ S) {p : Bool}
    (hC : C c = closed p) :
    step starMachine G C S c =
      if Set.ncard {v | C v = raised} = 1 then confirm (!p) else opened p := by
  rw [star_step_mem hS]
  simp only [starNext, hC, hc.raised_iff h]

open Classical in
theorem IsStar.step_confirm (hc : IsStar G c) (h : ∀ v, StarInv G C v) (hS : c ∈ S) {p : Bool}
    (hC : C c = confirm p) :
    step starMachine G C S c = if ∃ v, C v = raised then confirm p else opened p := by
  rw [star_step_mem hS]
  simp only [starNext, hC, hc.raised_iff h]

theorem star_step_verdict {p : Bool} (hC : C v = verdict p) :
    step starMachine G C S v = verdict p := by
  by_cases hv : v ∈ S
  · rw [star_step_mem hv]
    simp only [starNext, hC]
  · rw [step_of_notMem hv, hC]

/-! ## The parity of the counted leaves -/

/-- The number of counted leaves. -/
noncomputable def numCounted (C : G.graph.V → StarState) : ℕ := Set.ncard {v | C v = counted}

/-- The number of leaves that are counted or have raised their hand. -/
noncomputable def numActive (C : G.graph.V → StarState) : ℕ :=
  Set.ncard {v | C v = raised ∨ C v = counted}

/-- The center remembers the parity of the number of counted leaves; while it confirms a raised
hand, this leaf is counted already. -/
structure ParityInv (C : G.graph.V → StarState) (c : G.graph.V) : Prop where
  counted : ∀ p, C c = opened p ∨ C c = closed p → (p = true ↔ Even (numCounted C))
  confirm : ∀ p, C c = StarState.confirm p → (p = true ↔ Even (numActive C))
  verdict : ∀ p, C c = StarState.verdict p → (p = true ↔ Even (Set.ncard {v | v ≠ c}))

theorem numActive_eq_of_not_raised (h : ∀ v, C v ≠ raised) : numActive C = numCounted C := by
  simp [numActive, numCounted, h]

theorem numActive_eq_of_ncard_one (h1 : Set.ncard {v | C v = raised} = 1) :
    numActive C = numCounted C + 1 := by
  have h2 : {v | C v = raised ∨ C v = counted} = {v | C v = raised} ∪ {v | C v = counted} := rfl
  rw [numActive, numCounted, h2, Set.ncard_union_eq, h1, Nat.add_comm]
  refine Set.disjoint_left.2 fun v (hv : C v = raised) (hv' : C v = counted) => ?_
  rw [hv] at hv'
  cases hv'

theorem parityInv_step (hc : IsStar G c) (h : ∀ v, StarInv G C v) (hp : ParityInv C c)
    (S : Set G.graph.V) : ParityInv (step starMachine G C S) c := by
  classical
  have hleaf := fun v => hc.step_leaf h S (v := v)
  have hcC := hc.isCenter h
  have hcD := hc.isCenter (starInv_step h S)
  have hstay : c ∉ S → step starMachine G C S c = C c := fun h => step_of_notMem h
  have hopened := fun hS p => hc.step_opened h (S := S) (p := p) hS
  have hclosed := fun hS p => hc.step_closed h (S := S) (p := p) hS
  have hconfirm := fun hS p => hc.step_confirm h (S := S) (p := p) hS
  set D := step starMachine G C S with hD
  -- the counted leaves change only while the center confirms, and then no active leaf is lost
  have hcount : (∀ p v, C c = confirm p → C v ≠ raised) → numCounted D = numCounted C := by
    intro hr
    unfold numCounted
    congr 1
    ext v
    change D v = counted ↔ C v = counted
    by_cases hv : v = c
    · subst hv; simp [hcC.ne, hcD.ne]
    · rw [hleaf v hv]
      split_ifs with hS
      · exact leafNext_eq_counted_iff fun p => hr p v
      · rfl
  have hactive : (∀ p, C c ≠ opened p) → numActive D = numActive C := by
    intro ho
    unfold numActive
    congr 1
    ext v
    change D v = raised ∨ D v = counted ↔ C v = raised ∨ C v = counted
    by_cases hv : v = c
    · subst hv; simp [hcC.ne, hcD.ne]
    · rw [hleaf v hv]
      split_ifs with hS
      · exact leafNext_active_iff ho
      · rfl
  rcases hCc : C c with _ | _ | _ | p | p | p | p | _ <;>
    try exact absurd hcC (by rw [hCc]; exact id)
  · -- the center is open
    have hnum := hcount fun q v hq => by rw [hCc] at hq; cases hq
    have hpar := hp.counted p (Or.inl hCc)
    have hDc : D c = opened p ∨ D c = closed p ∨
        D c = StarState.verdict p ∧ ∀ v ≠ c, C v = counted := by
      by_cases hS : c ∈ S
      · have he := hopened hS p hCc
        split_ifs at he with h2
        · exact Or.inr (Or.inl he)
        · push Not at h2
          exact Or.inr (Or.inr ⟨he, h2⟩)
      · exact Or.inl ((hstay hS).trans hCc)
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rcases hDc with h1 | h1 | ⟨h1, -⟩ <;> rw [h1] at hq <;>
        rcases hq with hq | hq <;> cases hq <;> rwa [hnum]
    · rcases hDc with h1 | h1 | ⟨h1, -⟩ <;> rw [h1] at hq <;> cases hq
    · rcases hDc with h1 | h1 | ⟨h1, h2⟩ <;> rw [h1] at hq <;> cases hq
      rw [hpar, numCounted, show {v | C v = counted} = {v | v ≠ c} from Set.ext fun v =>
        ⟨fun (hv : C v = counted) hvc => hcC.ne.2 (hvc ▸ hv), fun hv => h2 v hv⟩]
  · -- the center is closed
    have hnum := hcount fun q v hq => by rw [hCc] at hq; cases hq
    have hact := hactive fun q hq => by rw [hCc] at hq; cases hq
    have hpar := hp.counted p (Or.inr hCc)
    have hDc : D c = opened p ∨ D c = closed p ∨
        D c = StarState.confirm (!p) ∧ Set.ncard {v | C v = raised} = 1 := by
      by_cases hS : c ∈ S
      · have he := hclosed hS p hCc
        split_ifs at he with h1
        · exact Or.inr (Or.inr ⟨he, h1⟩)
        · exact Or.inl he
      · exact Or.inr (Or.inl ((hstay hS).trans hCc))
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rcases hDc with h1 | h1 | ⟨h1, -⟩ <;> rw [h1] at hq <;>
        rcases hq with hq | hq <;> cases hq <;> rwa [hnum]
    · rcases hDc with h1 | h1 | ⟨h1, h2⟩ <;> rw [h1] at hq <;> cases hq
      rw [hact, numActive_eq_of_ncard_one h2, Nat.even_add_one, ← hpar]
      cases p <;> simp
    · rcases hDc with h1 | h1 | ⟨h1, -⟩ <;> rw [h1] at hq <;> cases hq
  · -- the center confirms a raised hand
    have hact := hactive fun q hq => by rw [hCc] at hq; cases hq
    have hpar := hp.confirm p hCc
    have hDc : D c = StarState.confirm p ∨ D c = opened p ∧ ∀ v, C v ≠ raised := by
      by_cases hS : c ∈ S
      · have he := hconfirm hS p hCc
        split_ifs at he with h1
        · exact Or.inl he
        · push Not at h1
          exact Or.inr ⟨he, h1⟩
      · exact Or.inl ((hstay hS).trans hCc)
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rcases hDc with h1 | ⟨h1, h2⟩ <;> rw [h1] at hq <;> rcases hq with hq | hq <;> cases hq
      rwa [hcount fun _ v _ => h2 v, ← numActive_eq_of_not_raised h2]
    · rcases hDc with h1 | ⟨h1, -⟩ <;> rw [h1] at hq <;> cases hq
      rwa [hact]
    · rcases hDc with h1 | ⟨h1, -⟩ <;> rw [h1] at hq <;> cases hq
  · -- the center has a verdict
    have hDc : D c = StarState.verdict p := star_step_verdict hCc
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;> rw [hDc] at hq
    · rcases hq with hq | hq <;> cases hq
    · cases hq
    · cases hq
      exact hp.verdict p hCc

theorem parityInv_reach (hc : IsStar G c) {D : G.graph.V → starMachine.Q}
    (hD : Reach SelectionMode.liberal starMachine G (initConfig starMachine G) D) :
    ParityInv D c := by
  induction hD with
  | refl =>
    have h : initConfig starMachine G c = opened true := by
      change (if G.labeling c then opened true else idle) = opened true
      rw [hc.1]; rfl
    have h0 : numCounted (initConfig starMachine G) = 0 := by
      rw [numCounted, show {v | initConfig starMachine G v = counted} = ∅ from
        Set.eq_empty_of_forall_notMem fun v hv => ?_, Set.ncard_empty]
      have hv' : (if G.labeling v then opened true else idle) = counted := hv
      split_ifs at hv'
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;> rw [h] at hp
    · rcases hp with hp | hp <;> cases hp
      simp [h0]
    · cases hp
    · cases hp
  | tail hE hs ih =>
    obtain ⟨S, -, rfl⟩ := hs
    exact parityInv_step hc (starInv_reach hE starInv_init) ih S

/-! ## Reaching a verdict -/

theorem star_select (C : G.graph.V → starMachine.Q) (S : Set G.graph.V) :
    Reach SelectionMode.liberal starMachine G C (step starMachine G C S) :=
  reach_step (show Permitted SelectionMode.liberal S from trivial) C

/-- When the center is open, one more leaf can be counted. -/
theorem star_progress (hc : IsStar G c) (h : ∀ v, StarInv G C v) {p : Bool}
    (hCc : C c = opened p) (hv : v ≠ c) (hCv : C v ≠ counted) :
    ∃ D, Reach SelectionMode.liberal starMachine G C D ∧ D c = opened (!p) ∧
      numCounted C < numCounted D := by
  classical
  -- the center in the state `x`, the leaf `v` in the state `y`, all other uncounted leaves idle
  let conf : StarState → StarState → G.graph.V → StarState := fun x y w =>
    if w = c then x else if C w = counted then counted else if w = v then y else idle
  have hconf : ∀ x y w, w ≠ c → w ≠ v → conf x y w = if C w = counted then counted else idle := by
    intro x y w h1 h2; simp [conf, h1, h2]
  have hconfc : ∀ x y, conf x y c = x := by simp [conf]
  have hconfv : ∀ x y, conf x y v = y := by simp [conf, hv, hCv]
  -- a step of the center alone
  have step_c : ∀ x x' y, step starMachine G (conf x y) {c} c = x' →
      step starMachine G (conf x y) {c} = conf x' y := by
    intro x x' y he
    funext w
    by_cases hw : w = c
    · subst hw; rw [he, hconfc]
    · rw [step_of_notMem hw]; simp [conf, hw]
  -- only `v` raises its hand
  have e₁ : step starMachine G C {w | w ≠ c ∧ (C w = raised ↔ w ≠ v)} =
      conf (opened p) raised := by
    funext w
    by_cases hw : w = c
    · subst hw
      rw [step_of_notMem (by simp), hCc, hconfc]
    · have hl := hc.isLeaf h hw
      rw [hc.step_leaf h _ hw, hCc]
      by_cases hwv : w = v
      · subst hwv
        rw [hconfv]
        cases hCw : C w <;> simp_all [leafNext, IsOpened, IsLeaf]
      · rw [hconf _ _ _ hw hwv]
        cases hCw : C w <;> simp_all [leafNext, IsOpened, IsLeaf]
  have h₁ := starInv_step h {w | w ≠ c ∧ (C w = raised ↔ w ≠ v)}
  rw [e₁] at h₁
  -- the center closes, and confirms the hand of `v`
  have e₂ := step_c _ (closed p) _ (by
    rw [hc.step_opened h₁ (Set.mem_singleton c) (hconfc _ _),
      ite_eq_left ⟨v, hv, by rw [hconfv]; simp⟩])
  have h₂ := starInv_step h₁ {c}
  rw [e₂] at h₂
  have e₃ := step_c _ (confirm (!p)) _ (by
    rw [hc.step_closed h₂ (Set.mem_singleton c) (hconfc _ _), ite_eq_left]
    rw [show {w | conf (closed p) raised w = raised} = {v} from ?_, Set.ncard_singleton]
    ext w
    change conf (closed p) raised w = raised ↔ w = v
    by_cases hw : w = c
    · subst hw; simp [hconfc, hv.symm]
    · by_cases hwv : w = v
      · subst hwv; simp [hconfv]
      · rw [hconf _ _ _ hw hwv]; split_ifs <;> simp [hwv])
  have h₃ := starInv_step h₂ {c}
  rw [e₃] at h₃
  -- the leaf `v` is counted, and the center opens again
  have e₄ : step starMachine G (conf (confirm (!p)) raised) {v} = conf (confirm (!p)) counted := by
    funext w
    by_cases hwv : w = v
    · subst hwv
      rw [hc.step_leaf h₃ _ hv, ite_eq_left (Set.mem_singleton w), hconfc, hconfv, hconfv]
      simp [leafNext, IsOpened, IsConfirm]
    · rw [step_of_notMem hwv]; simp [conf, hwv]
  have h₄ := starInv_step h₃ {v}
  rw [e₄] at h₄
  have e₅ := step_c _ (opened (!p)) _ (by
    rw [hc.step_confirm h₄ (Set.mem_singleton c) (hconfc _ _), ite_eq_right]
    rintro ⟨w, hw⟩
    by_cases hwc : w = c
    · subst hwc; rw [hconfc] at hw; cases hw
    · by_cases hwv : w = v
      · subst hwv; rw [hconfv] at hw; cases hw
      · rw [hconf _ _ _ hwc hwv] at hw; split_ifs at hw)
  refine ⟨conf (opened (!p)) counted, ?_, hconfc _ _, ?_⟩
  · rw [← e₅, ← e₄, ← e₃, ← e₂, ← e₁]
    exact (star_select _ _).trans ((star_select _ _).trans ((star_select _ _).trans
      ((star_select _ _).trans (star_select _ _))))
  · refine Set.ncard_lt_ncard ⟨fun w (hw : C w = counted) => ?_, fun hsub => hCv (hsub ?_)⟩
      (Set.toFinite _)
    · have hwc : w ≠ c := by rintro rfl; rw [hCc] at hw; cases hw
      change conf (opened (!p)) counted w = counted
      simp [conf, hwc, hw]
    · exact hconfv _ _

theorem star_verdict_of_opened (hc : IsStar G c) (m : ℕ) :
    ∀ (C : G.graph.V → starMachine.Q) (p : Bool), (∀ v, StarInv G C v) → C c = opened p →
      Set.ncard {v | v ≠ c} ≤ numCounted C + m →
      ∃ D, Reach SelectionMode.liberal starMachine G C D ∧ ∃ q, D c = StarState.verdict q := by
  classical
  induction m with
  | zero =>
    intro C p h hCc hm
    refine ⟨_, star_select C {c}, p, ?_⟩
    rw [hc.step_opened h (Set.mem_singleton c) hCc, ite_eq_right]
    rintro ⟨v, hv, hCv⟩
    have hlt : numCounted C < Set.ncard {v | v ≠ c} := by
      refine Set.ncard_lt_ncard ⟨fun w (hw : C w = counted) hwc => ?_, fun hsub => hCv (hsub hv)⟩
        (Set.toFinite _)
      subst hwc
      rw [hw] at hCc
      cases hCc
    omega
  | succ m ih =>
    intro C p h hCc hm
    by_cases hall : ∃ v ≠ c, C v ≠ counted
    · obtain ⟨v, hv, hCv⟩ := hall
      obtain ⟨D, hD, h1, h2⟩ := star_progress hc h hCc hv hCv
      obtain ⟨E, hE, hq⟩ := ih D _ (starInv_reach hD h) h1 (by omega)
      exact ⟨E, hD.trans hE, hq⟩
    · refine ⟨_, star_select C {c}, p, ?_⟩
      rw [hc.step_opened h (Set.mem_singleton c) hCc, ite_eq_right hall]

/-- Every configuration on a star can reach a verdict of the center. -/
theorem star_reach_verdict (hc : IsStar G c) (h : ∀ v, StarInv G C v) :
    ∃ D, Reach SelectionMode.liberal starMachine G C D ∧ ∃ q, D c = StarState.verdict q := by
  classical
  have of_opened : ∀ (C : G.graph.V → starMachine.Q) (p : Bool), (∀ v, StarInv G C v) →
      C c = opened p →
      ∃ D, Reach SelectionMode.liberal starMachine G C D ∧ ∃ q, D c = StarState.verdict q :=
    fun C p h hCc => star_verdict_of_opened hc _ C p h hCc (Nat.le_add_left _ _)
  have of_confirm : ∀ (C : G.graph.V → starMachine.Q) (p : Bool), (∀ v, StarInv G C v) →
      C c = confirm p →
      ∃ D, Reach SelectionMode.liberal starMachine G C D ∧ ∃ q, D c = StarState.verdict q := by
    intro C p h hCc
    -- all raised hands are counted, and the center opens
    have h₁ := starInv_step h {v | C v = raised}
    have e₁ : step starMachine G C {v | C v = raised} c = confirm p :=
      (step_of_notMem fun hS => by
        rw [show C c = raised from hS] at hCc; cases hCc).trans hCc
    obtain ⟨D, hD, hq⟩ := of_opened _ p (starInv_step h₁ {c}) (by
      rw [hc.step_confirm h₁ (Set.mem_singleton c) e₁, ite_eq_right]
      rintro ⟨v, hv⟩
      by_cases hvc : v = c
      · subst hvc; rw [e₁] at hv; cases hv
      · rw [hc.step_leaf h _ hvc, hCc] at hv
        split_ifs at hv with hS
        · rw [show C v = raised from hS] at hv
          simp [leafNext, IsOpened, IsConfirm] at hv
        · exact hS hv)
    exact ⟨D, (star_select C _).trans ((star_select _ _).trans hD), hq⟩
  have hcC := hc.isCenter h
  rcases hCc : C c with _ | _ | _ | p | p | p | p | _ <;>
    try exact absurd hcC (by rw [hCc]; exact id)
  · exact of_opened C p h hCc
  · have h₁ := starInv_step h {c}
    have he := hc.step_closed h (Set.mem_singleton c) hCc
    split_ifs at he
    · obtain ⟨D, hD, hq⟩ := of_confirm _ _ h₁ he
      exact ⟨D, (star_select C _).trans hD, hq⟩
    · obtain ⟨D, hD, hq⟩ := of_opened _ _ h₁ he
      exact ⟨D, (star_select C _).trans hD, hq⟩
  · exact of_confirm C p h hCc
  · exact ⟨C, Reach.refl _, p, hCc⟩

end Star

/-- On a graph that is not a star, some vertex notices a violation at its first move. -/
theorem star_visits_bad (hG : ¬ ∃ c, IsStar G c) {σ : ℕ → Set G.graph.V}
    (hσ : ∀ v n, ∃ i ≥ n, v ∈ σ i) : ∃ i v, run starMachine G σ i v = StarState.bad := by
  classical
  -- a vertex that violates the local conditions of a star
  have hviol : ∃ v, (G.labeling v = false ∧ ¬ (numNeighbors G v = 1 ∧ ∃ w, G.graph.G.Adj v w ∧
      G.labeling w = true)) ∨ (G.labeling v = true ∧ ∃ w, G.graph.G.Adj v w ∧
      G.labeling w = true) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ : ∃ c, G.labeling c = true := by
      let v : G.graph.V := Classical.arbitrary _
      cases hv : G.labeling v
      · obtain ⟨-, w, -, hw⟩ := (hcon v).1 hv
        exact ⟨w, hw⟩
      · exact ⟨v, hv⟩
    refine hG ⟨c, isStar_of_forall hc fun w hw => ?_⟩
    have hl : G.labeling w = false := Bool.eq_false_iff.2 ((hcon c).2 hc w hw)
    exact ⟨hl, ((hcon w).1 hl).1⟩
  obtain ⟨v, hv⟩ := hviol
  have hex : ∃ i, v ∈ σ i := let ⟨i, _, hi⟩ := hσ v 0; ⟨i, hi⟩
  have hfirst : ∀ j ≤ Nat.find hex, run starMachine G σ j v =
      if G.labeling v then opened true else idle := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [run_succ, step_of_notMem (Nat.find_min hex (by omega)), ih (by omega)]
  have hvS := Nat.find_spec hex
  have hinv : ∀ w, StarInv G (run starMachine G σ (Nat.find hex)) w :=
    starInv_reach (reach_run (s := SelectionMode.liberal) (fun _ => trivial) (Nat.zero_le _))
      starInv_init
  have hv0 := hfirst _ le_rfl
  refine ⟨Nat.find hex + 1, v, ?_⟩
  rw [run_succ, star_step_mem hvS]
  rcases hv with ⟨hl, hbad⟩ | ⟨hl, w, hw, hwl⟩
  · rw [hl] at hv0
    simp only [starNext, hv0, Bool.false_eq_true, ite_false]
    rw [ite_eq_right]
    rintro ⟨h1, w, hw, hw'⟩
    exact hbad ⟨h1, w, hw, (hinv w).center hw'⟩
  · rw [hl] at hv0
    simp only [starNext, hv0, ite_true]
    refine ite_eq_left ⟨w, hw, fun h => ?_⟩
    have := (hinv w).leaf h
    rw [hwl] at this
    cases this

/-- The machine decides by flags whether a graph is a star with an even number of leaves. -/
theorem star_flagDecides :
    FlagDecides starMachine {StarState.verdict true} {StarState.verdict false, StarState.bad}
      SelectionMode.liberal FairnessMode.strong evenStars := by
  classical
  intro G
  have hreach : ∀ σ ∈ fairSchedules SelectionMode.liberal FairnessMode.strong G.graph.V, ∀ i,
      Reach SelectionMode.liberal starMachine G (initConfig starMachine G)
        (run starMachine G σ i) := fun σ hσ i => reach_run (fair_permitted hσ) (Nat.zero_le i)
  -- on a star every run reaches the right verdict, and no other one
  have hstar : ∀ c, IsStar G c → ∀ b : Bool, (b = true ↔ Even (Set.ncard {v | v ≠ c})) →
      ∀ σ ∈ fairSchedules SelectionMode.liberal FairnessMode.strong G.graph.V,
        (∃ i v, run starMachine G σ i v = StarState.verdict b) ∧
        ∀ i v, run starMachine G σ i v ≠ StarState.verdict (!b) ∧
          run starMachine G σ i v ≠ StarState.bad := by
    intro c hc b hb σ hσ
    have hval : ∀ i q, run starMachine G σ i c = StarState.verdict q → q = b := fun i q hq =>
      Bool.eq_iff_iff.2 (((parityInv_reach hc (hreach σ hσ i)).verdict q hq).trans hb.symm)
    refine ⟨?_, fun i v => ⟨fun h => ?_, fun h => ?_⟩⟩
    · let X : Set (G.graph.V → starMachine.Q) := {D | ∃ q, D c = StarState.verdict q}
      have hX : ∀ C, Reach SelectionMode.liberal starMachine G (run starMachine G σ 0) C →
          ∃ D ∈ X, Reach SelectionMode.liberal starMachine G C D := by
        intro C hC
        obtain ⟨D, hD, hq⟩ := star_reach_verdict hc (starInv_reach hC starInv_init)
        exact ⟨D, hq, hD⟩
      obtain ⟨i, -, q, hq⟩ := strong_visits hσ X 0 hX 0
      exact ⟨i, c, by rw [hq, hval i q hq]⟩
    · have h1 := (starInv_reach (hreach σ hσ i) starInv_init v).verdict _ h
      have hvc : v = c := by
        by_contra hvc
        have h2 := (hc.2 v hvc).1
        rw [h1.1] at h2
        cases h2
      subst hvc
      have := hval i _ h
      cases b <;> simp at this
    · exact (starInv_reach (hreach σ hσ i) starInv_init v).bad h ⟨c, hc⟩
  constructor
  · rintro ⟨c, hc, heven⟩ σ hσ
    obtain ⟨h1, h2⟩ := hstar c hc true (by simp [heven]) σ hσ
    refine ⟨h1, ?_⟩
    rintro ⟨i, v, hv | hv⟩
    · exact (h2 i v).1 hv
    · exact (h2 i v).2 hv
  · intro hG σ hσ
    by_cases hs : ∃ c, IsStar G c
    · obtain ⟨c, hc⟩ := hs
      have hodd : ¬ Even (Set.ncard {v | v ≠ c}) := fun h => hG ⟨c, hc, h⟩
      obtain ⟨⟨i, v, hv⟩, h2⟩ := hstar c hc false (by simp [hodd]) σ hσ
      exact ⟨⟨i, v, Or.inl hv⟩, fun ⟨j, w, hw⟩ => (h2 j w).1 hw⟩
    · obtain ⟨i, v, hv⟩ := star_visits_bad hs (fun v n => fair_exists_ge hσ v n)
      exact ⟨⟨i, v, Or.inr hv⟩, fun ⟨j, w, hw⟩ =>
        hs ⟨w, (starInv_reach (hreach σ hσ j) starInv_init w).verdict _ hw⟩⟩

end

/-- With counting detection, halting acceptance, liberal selection and strong fairness, the stars
with an even number of leaves are decided. -/
public theorem evenStars_mem :
    evenStars ∈ classPower ⟨Detection.counting, AcceptanceMode.halting, SelectionMode.liberal,
      FairnessMode.strong⟩ := by
  rw [mem_classPower_iff]
  obtain ⟨M, hβ, hM, h⟩ := star_flagDecides.exists_halting (by simp)
  exact ⟨M, show 1 < M.β by rw [hβ]; norm_num, hM, h⟩

end Cslib.DistributedAutomataSchedulers
