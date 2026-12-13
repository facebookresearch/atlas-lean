/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Anonymous run exits on an address graph

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan uses collisions in a static address table. The
unlabelled run-exit measurements and global ambiguity classification are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.UnorderedRunExitAddressPairs

/-- **Unlabelled run of length $k+1$ followed by the other address.** For i.i.d.
draws of distinct addresses with probabilities $x,y$ ($x+y\le1$) the two possible run
orientations have combined probability $xy(x^k+y^k)$; the formula extends algebraically
to arbitrary real weights. The instrument multiplies the formula by $g$ and adds $f$;
these calibration parameters may be different for every probed pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan uses hash-table address collisions. The anonymous
run-and-exit register is defined here. -/
def readout (x y g f : ℝ) (k : ℕ) := f+g*(x*y)*(x^k+y^k)

private theorem localFit (x y X Y g G f F : ℝ) (px : x ∈ Set.Ioo (0 : ℝ) 1)
    (py : y ∈ Set.Ioo (0 : ℝ) 1) (different : x ≠ y) (gain : 0 < g)
    (obs : ∀ k ≤ 4, readout x y g f k = readout X Y G F k) :
    g=G ∧ f=F ∧ ((x=X ∧ y=Y) ∨ (x=Y ∧ y=X)) := by
  let k := g*(x*y); let K := G*(X*Y)
  let a := k*(x-1); let b := k*(y-1); let A := K*(X-1); let B := K*(Y-1)
  have eq n (hn : n≤3) : a*x^n+b*y^n=A*X^n+B*Y^n := by
    have s := obs n (by omega); have t := obs (n+1) (by omega)
    dsimp only [a,b,A,B,k,K,readout] at *; linear_combination t-s
  have u := eq 0 (by decide); have v := eq 1 (by decide)
  have w := eq 2 (by decide); have z := eq 3 (by decide)
  have h : a*(x-X)*(x-Y)+b*(y-X)*(y-Y)=0 := by linear_combination w-(X+Y)*v+X*Y*u
  have j : x*a*(x-X)*(x-Y)+y*b*(y-X)*(y-Y)=0 := by linear_combination z-(X+Y)*w+X*Y*v
  have pk : k≠0 := (mul_pos gain (mul_pos px.1 py.1)).ne'
  have first : x=X ∨ x=Y := by
    have t : ((x-y)*a)*((x-X)*(x-Y))=0 := by linear_combination j-y*h
    have zero := (mul_eq_zero.mp t).resolve_left (mul_ne_zero (sub_ne_zero.mpr different)
      (mul_ne_zero pk (sub_ne_zero.mpr px.2.ne)))
    exact (mul_eq_zero.mp zero).imp sub_eq_zero.mp sub_eq_zero.mp
  have second : y=X ∨ y=Y := by
    have t : ((x-y)*b)*((y-X)*(y-Y))=0 := by linear_combination x*h-j
    have zero := (mul_eq_zero.mp t).resolve_left (mul_ne_zero (sub_ne_zero.mpr different)
      (mul_ne_zero pk (sub_ne_zero.mpr py.2.ne)))
    exact (mul_eq_zero.mp zero).imp sub_eq_zero.mp sub_eq_zero.mp
  have axes : (x=X ∧ y=Y) ∨ (x=Y ∧ y=X) := by
    rcases first with l|l <;> rcases second with r|r
    · exact (different (l.trans r.symm)).elim
    · exact .inl ⟨l,r⟩
    · exact .inr ⟨l,r⟩
    · exact (different (l.trans r.symm)).elim
  have normal : ∀ H h,readout x y g f 0=readout x y H h 0 → readout x y g f 1=readout x y H h 1 →
      g=H ∧ f=h := by
    intro H h one two; dsimp only [readout] at one two
    have coeff : x*y*(2-x-y)≠0 := (mul_pos (mul_pos px.1 py.1) (by linarith only [px.2,py.2])).ne'
    have gg : g=H := by apply mul_right_cancel₀ coeff; linear_combination one-two
    subst H; exact ⟨rfl,by linarith only [one]⟩
  have sym n : readout y x G F n=readout x y G F n := by dsimp only [readout]; ring
  have e := obs 0 (by decide); have t := obs 1 (by decide)
  rcases axes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(normal _ _ e t).1,(normal _ _ e t).2,.inl ⟨rfl,rfl⟩⟩
  · rw [sym] at e t; exact ⟨(normal _ _ e t).1,(normal _ _ e t).2,.inr ⟨rfl,rfl⟩⟩

/-- **On a connected bipartite probe graph the only nontrivial fit is a shore swap.**
Each reference edge joins different positive weights below one. Each probed edge has
strictly positive reference gain, and the readings use $k=0,\dots,4$. Every vertex is
reachable by probed edges from the root. With five run lengths per edge,
an exact fit must preserve both edge registers and all vertex weights, except when
each shore has a single weight: then these two weights may be exchanged globally.
Only probed edges constrain the calibration parameters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan hashes keys to named addresses. The graph-wide
labeling inverse from ambiguous pair run lengths is derived here. -/
theorem identify {V : Type*} (E : V → V → Prop) (side : V → Bool) (o : V)
    (reach : ∀ i, Relation.ReflTransGen E o i)
    (bip : ∀ i j, E i j → side i ≠ side j) (p q : V → ℝ) (f F g G : V → V → ℝ)
    (pos : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (sep : ∀ i j, E i j → p i ≠ p j ∧ 0 < g i j) :
    (∀ i j,E i j → ∀ k≤4,readout (p i) (p j) (g i j) (f i j) k=
        readout (q i) (q j) (G i j) (F i j) k) ↔
      (∀ i j,E i j → g i j=G i j ∧ f i j=F i j) ∧
        (p=q ∨ ∃ a b : ℝ,∀ i,p i=(if side i then a else b) ∧ q i=(if side i then b else a)) := by
  classical
  have along (v : V → ℝ) (eq : ∀ i j,E i j → v i=v j) i : v o=v i := by
    induction reach i with
    | refl => rfl
    | tail _ h ih => exact ih.trans (eq _ _ h)
  constructor
  · intro obs; have fits i j h := localFit _ _ _ _ _ _ _ _ (pos i) (pos j) (sep i j h).1
      (sep i j h).2 (obs i j h)
    refine ⟨fun i j h ↦ ⟨(fits i j h).1,(fits i j h).2.1⟩,?_⟩
    let tag := fun i ↦ if p i=q i then (0:ℝ) else 1
    have flags i j (h : E i j) : tag i=tag j := by
      rcases (fits i j h).2.2 with ⟨a,b⟩|⟨a,b⟩
      · simp [tag,a,b]
      · have l : p i≠q i := b ▸ (sep i j h).1; have r : p j≠q j := a ▸ Ne.symm (sep i j h).1
        simp [tag,l,r]
    by_cases eq : p o=q o
    · left; funext i; have h := along tag flags i; by_contra ne; norm_num [tag,eq,ne] at h
    · right; have swap i j (h : E i j) : p i=q j ∧ p j=q i := by
        rcases (fits i j h).2.2 with ⟨l,_⟩|s
        · have t := along tag flags i; norm_num [tag,eq,l] at t
        · exact s
      let l := fun i ↦ if side i then p i else q i; let r := fun i ↦ if side i then q i else p i
      have stable i j (h : E i j) : l i=l j ∧ r i=r j := by
        obtain ⟨a,b⟩ := swap i j h; have z := bip i j h
        cases e : side i <;> cases d : side j <;> simp_all [l,r]
      refine ⟨l o,r o,?_⟩; intro i
      have a := along l (fun i j h ↦ (stable i j h).1) i
      have b := along r (fun i j h ↦ (stable i j h).2) i
      rw [a,b]; cases e : side i <;> simp [l,r,e]
  · rintro ⟨cal,word⟩ i j h k _; obtain ⟨a,b⟩ := cal i j h; rw [a,b]
    rcases word with rfl|⟨u,v,z⟩
    · rfl
    · rw [(z i).1,(z j).1,(z i).2,(z j).2]; have diff := bip i j h
      cases e : side i <;> cases d : side j <;> simp_all [readout] <;> ring

end MathlibExt.Combinatorics.UnorderedRunExitAddressPairs
