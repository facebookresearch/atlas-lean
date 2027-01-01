/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Numerical.FixedPointFIR
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! # Compressing interval seek logs before either endpoint is supplied -/

@[expose] public section
namespace SeekForm

/-- **A gate retains a whole common interval; a hinge retains two fixed addresses and a charge.**
A canonical gate has positive width. A singleton gate is recorded as a hinge with
the same two addresses and zero internal charge.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape addresses. The endpoint-independent records are local. Defined here. -/
inductive Form where
  | gate (lo hi : ℤ)
  | hinge (first last charge : ℤ)
  deriving DecidableEq

/-- **Project an address onto a closed service interval.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape addresses. This is an abbreviation for
`CSLibExt.Algorithms.Numerical.FixedPointFIR.saturate`. -/
abbrev clamp (l h x : ℤ) :=
  CSLibExt.Algorithms.Numerical.FixedPointFIR.saturate l h x
/-- **Store the first interval, using a hinge when it is a single cell.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape addresses. The interval readout is local. Defined here. -/
def seed (l h : ℤ) := if l=h then Form.hinge l l 0 else .gate l h
/-- **Update an endpoint-independent record after one more service interval.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape addresses. The interval readout is local. Defined here. -/
def extend (F : Form) (i : ℤ × ℤ) : Form := match F with
  | .hinge a b c => let y := clamp i.1 i.2 b; .hinge a y (c+|b-y|)
  | .gate l h => if h < i.1 then .hinge h i.1 (i.1-h) else if i.2 < l then .hinge l i.2 (l-i.2)
                 else seed (max l i.1) (min h i.2)
/-- **Evaluate the compressed end position and travel from a supplied start.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape addresses. The interval readout is local. Defined here. -/
def state (F : Form) (s : ℤ) : ℤ × ℤ := match F with
  | .gate l h => let y := clamp l h s; (y,|s-y|)
  | .hinge a b c => (b,|s-a|+c)

/-- **Fold a nonempty interval log into its endpoint-independent form.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
addressed motion. The interval summarizer is local. Defined here. -/
def compress (l h : ℤ) (rest : List (ℤ × ℤ)) := rest.foldl extend (seed l h)

/-- **Two logs have the same bills at every pair of endpoints exactly when their forms agree.**
The bill uses the projected service itinerary, charging unit distance and the last
leg to the requested finish. The end position and spent distance depend on the
start through one clamp while a positive-width gate survives. Afterwards the end
position is fixed and the spent distance is one absolute-value function of the
start. Thus a single finite record suffices for all endpoints, and unequal
canonical records can always be distinguished by endpoint choices.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed cells. The two-endpoint normal form is local. Proved here. -/
theorem equivalence (l h L H : ℤ) (v w : List (ℤ × ℤ)) (ok : l ≤ h) (OK : L ≤ H)
    (good : ∀ i ∈ v, i.1 ≤ i.2) (GOOD : ∀ i ∈ w, i.1 ≤ i.2) :
    let walk := fun (s : ℤ) (u : List (ℤ × ℤ)) => u.foldl (fun (p : ℤ × ℤ) i =>
      let y := clamp i.1 i.2 p.1; (y,p.2+|p.1-y|)) (s,0)
    let bill := fun s t u => let p := walk s u; p.2+|p.1-t|
    ((∀ s,walk s ((l,h)::v)=state (compress l h v) s) ∧
      ((∀ s t,bill s t ((l,h)::v)=bill s t ((L,H)::w)) ↔ compress l h v=compress L H w)) := by
  intro walk bill
  let valid := fun F : Form => match F with | .gate a b => a<b | .hinge _ _ _ => True
  have initial a b (ab : a≤b) : valid (seed a b) := by
    dsimp [seed]; split_ifs <;> dsimp [valid]; omega
  have hop (F : Form) a b (ab : a≤b) (ok : valid F) : valid (extend F (a,b)) := by
    cases F with
    | hinge => trivial
    | gate l h =>
      change l<h at ok; dsimp [extend]; split_ifs <;> first | trivial | apply initial; omega
  have start a b s (ab : a≤b) : state (seed a b) s=(clamp a b s,|s-clamp a b s|) := by
    dsimp [seed]; split_ifs <;>
      simp [state, clamp, CSLibExt.Algorithms.Numerical.FixedPointFIR.saturate, *]
  have step F s a b (ab : a≤b) (vf : valid F) :
      state (extend F (a,b)) s=(clamp a b (state F s).1,
        (state F s).2+|(state F s).1-clamp a b (state F s).1|) := by
    cases F with
    | hinge => simp [extend,state,add_assoc]
    | gate l h =>
      change l<h at vf; dsimp [extend]; split_ifs <;>
        try rw [start _ _ _ (by omega)]
      all_goals apply Prod.ext <;>
        simp only [state, clamp, CSLibExt.Algorithms.Numerical.FixedPointFIR.saturate,
          abs_eq_max_neg] <;> omega
  have follow F (u : List (ℤ × ℤ)) s (vf : valid F) (legal : ∀ i ∈ u, i.1 ≤ i.2) :
      valid (u.foldl extend F) ∧
      u.foldl (fun (p : ℤ × ℤ) i => let y := clamp i.1 i.2 p.1; (y,p.2+|p.1-y|)) (state F s)=
        state (u.foldl extend F) s := by
    induction u generalizing F with
    | nil => exact ⟨vf,rfl⟩
    | cons e u ih => obtain ⟨a,b⟩ := e; have ab := legal _ (List.mem_cons_self ..)
                     simpa only [List.foldl_cons,←step F s a b ab vf] using
                       ih (extend F (a,b)) (hop _ _ _ ab vf)
                         (fun i m => legal _ (List.mem_cons_of_mem _ m))
  have finish a b u s (ab : a≤b) (gu : ∀ i ∈ u, i.1 ≤ i.2) : valid (compress a b u) ∧
      walk s ((a,b)::u)=state (compress a b u) s := by
    have v := follow _ u s (initial a b ab) gu
    simpa only [walk,List.foldl_cons,Prod.fst,Prod.snd,zero_add,compress,start a b s ab] using v
  refine ⟨fun s => (finish _ _ v s ok good).2,?_⟩
  have A := (finish _ _ v 0 ok good).1; have B := (finish _ _ w 0 OK GOOD).1
  have decode {a b c d : ℤ} (hh : ∀ t,a+|b-t|=c+|d-t|) : a=c ∧ b=d := by
    have p := hh b; have q := hh d; simp only [abs_eq_max_neg] at p q; omega
  constructor
  · intro e
    have both (s : ℤ) : (state (compress l h v) s).2=(state (compress L H w) s).2 ∧
        (state (compress l h v) s).1=(state (compress L H w) s).1 := by
      apply decode; intro t; have m := e s t; dsimp only [bill] at m
      rwa [(finish _ _ v s ok good).2,(finish _ _ w s OK GOOD).2] at m
    generalize fa : compress l h v=F at A both ⊢; generalize fb : compress L H w=G at B both ⊢
    cases F with
    | gate a b =>
      change a<b at A; cases G with
      | gate c d => change c<d at B; have fl := (both (min a c)).2; have fh := (both (max b d)).2
                    dsimp [state, clamp,
                      CSLibExt.Algorithms.Numerical.FixedPointFIR.saturate] at fl fh
                    congr 1 <;> omega
      | hinge c d k =>
          have x := (both a).2; have y := (both b).2
          dsimp [state, clamp, CSLibExt.Algorithms.Numerical.FixedPointFIR.saturate] at x y; omega
    | hinge a b k =>
      cases G with
      | gate c d => change c<d at B; have x := (both c).2; have y := (both d).2
                    dsimp [state, clamp,
                      CSLibExt.Algorithms.Numerical.FixedPointFIR.saturate] at x y; omega
      | hinge c d j =>
        have pos := (both a).2
        have eq := decode (a:=k) (b:=a) (c:=j) (d:=c) (fun s => by
                         have t := (both s).1
                         dsimp [state] at t
                         rw [abs_sub_comm a s,abs_sub_comm c s,add_comm k,add_comm j]
                         exact t)
        dsimp [state] at pos; congr 1 <;> omega
  · intro e s t; dsimp only [bill]; rw [(finish _ _ v s ok good).2,(finish _ _ w s OK GOOD).2,e]

end SeekForm
