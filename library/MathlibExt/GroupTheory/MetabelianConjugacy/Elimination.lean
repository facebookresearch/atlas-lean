/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianConjugacy.OrbitDetection

/-!
# Elimination of variables from module orbit problems

Windows of multiplication maps and implications between spans. For finite `I` and primitive
codings of `I, J`, recursive enumerability for empty premise lists of variables implies it
for duplicate-free premise lists contained in the conclusion list (`implication_RE`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal

noncomputable section

open FreeAbelianGroup (of)
variable {A M G I J : Type} [CommGroup A] [AddCommGroup M] [Group G]

namespace OrbitReduction

open PolynomialSearch
variable {B : Type} [AddCommGroup B] [Module (Pol I) B]
variable {s t : List I} {x y z : B}
variable (K : Submodule (Pol I) (Row I J))

namespace ExtraVariable

variable {D : Type} [AddCommGroup D] [Module (Pol (Option I)) D]
variable {D' : Type} [AddCommGroup D'] [Module (Pol I) D']

namespace Eliminate

variable {R E H : Type} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup H] [Module R H]

/-- The sum of the images of `U` under the powers `T ^ k` with `k < n`. -/
def window (T : Module.End R E) (U : Submodule R E) : ℕ → Submodule R E
  | 0 => ⊥
  | n+1 => U ⊔ (window T U n).map T

variable (T : Module.End R E) (U : Submodule R E)

/-- One more step of the window adds `U` to the image of the previous window. -/
theorem window_mem {x : E} (n : ℕ) : x ∈ window T U (n+1) ↔
    ∃ u ∈ U, ∃ v ∈ window T U n, u + T v = x := by
  rw [window,Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,_,⟨v,hv,rfl⟩,e⟩
    exact ⟨u,hu,v,hv,e⟩
  · rintro ⟨u,hu,v,hv,rfl⟩
    exact ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩

private theorem win_succ (n : ℕ) : window T U (n+1) = U ⊔ (window T U n).map T := rfl

/-- The windows grow with the number of steps. -/
theorem window_mono : Monotone (window T U) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [window]; exact bot_le
  | succ n ih => rw [win_succ T U (n+1),
      win_succ T U n]; exact sup_le_sup le_rfl (Submodule.map_mono ih)

private theorem window_add (a b : ℕ) : window T U (a+b) =
    window T U a ⊔ (window T U b).map (T^a) := by
  induction a with
  | zero => simp [window,show (1 : Module.End R E) = LinearMap.id from rfl]
  | succ a ih =>
    rw [Nat.succ_add,win_succ,ih,Submodule.map_sup,← sup_assoc,← Submodule.map_comp,
      pow_succ',Module.End.mul_eq_comp,win_succ T U a]

private theorem window_iter {W : Submodule R E} {k : ℕ} (h : U ≤ window T W k) (n : ℕ) :
    window T U n ≤ window T W (n+k) := by
  induction n with
  | zero => rw [window]; exact bot_le
  | succ n ih =>
    rw [win_succ,Nat.succ_add,win_succ T W (n+k)]
    apply sup_le
    · rw [← win_succ T W (n+k)]
      exact h.trans (window_mono T W (by omega))
    · exact le_sup_of_le_right (Submodule.map_mono ih)

/-- An injective map with image disjoint from `W` can be cancelled from windows of `W`. -/
theorem cancel_window (inj : Function.Injective T) (W : Submodule R E)
    (hw : Disjoint W (LinearMap.range T)) (n k : ℕ) {x : E}
    (hx : (T^n) x ∈ window T W (n+k)) : x ∈ window T W k := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp,Nat.succ_add,window_mem] at hx
    obtain ⟨u,hu,v,hv,e⟩ := hx
    have he : u ∈ LinearMap.range T := ⟨(T ^ n) x - v, by rw [map_sub, ← e, add_sub_cancel_right]⟩
    have hz := (Submodule.disjoint_def.mp hw) u hu he
    rw [hz, zero_add] at e
    exact ih ((inj e) ▸ hv)

/-- A bounded residual after a zero prefix. -/
private def states (n : ℕ) := (window T U n).comap (T^n)

private theorem states_mono : Monotone (states T U) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [states,Submodule.mem_comap,pow_succ',mul_apply_eq_comp,window_mem]
  exact ⟨0,U.zero_mem,_,hx,zero_add _⟩

private theorem stable [IsNoetherianRing R] (inj : Function.Injective T)
    (W : Submodule R E) (hw : Disjoint W (LinearMap.range T)) (fg : W.FG)
    (k : ℕ) (hk : U ≤ window T W k) : ∃ d : ℕ, states T U (d+1) ≤ states T U d := by
  have fin (n : ℕ) : (window T W n).FG := by
    induction n with
    | zero => rw [window]; exact Submodule.fg_bot
    | succ n ih => rw [window]; exact fg.sup (ih.map T)
  let P := window T W k
  have := isNoetherian_of_fg_of_noetherian P (fin k)
  let C (n : ℕ) := (states T U n).comap P.subtype
  have hm : Monotone C := fun _ _ h => Submodule.comap_mono (states_mono T U h)
  have hb (n : ℕ) : states T U n ≤ P := fun _ hx =>
    cancel_window T inj W hw n k (window_iter T U hk n hx)
  obtain ⟨d,hd⟩ := monotone_stabilizes_iff_noetherian.mpr this ⟨C,hm⟩
  refine ⟨d,fun x hx => ?_⟩
  have he : (⟨x,hb _ hx⟩ : P) ∈ C (d+1) := hx
  have eq : C d = C (d+1) := hd _ (Nat.le_succ _)
  rw [← eq] at he
  exact he

private theorem window_map (S : Module.End R H) (A : Submodule R H) (F : H →ₗ[R] E)
    (c : ∀ z, F (S z) = T (F z)) (n : ℕ) :
    (window S A n).map F = window T (A.map F) n := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [win_succ,Submodule.map_sup,← Submodule.map_comp,
      show F.comp S = T.comp F from LinearMap.ext c,Submodule.map_comp,ih,win_succ T]

/-- Suppose `T` is injective, `F` intertwines `S` and `T`, and `N` is stable under `S`.
If the state space for `A.map F` at `d+1` lies in that at `d`, containment of the kernel
of `F` in `N` on the window of length `d+1` implies it on every window. -/
private theorem bounded_kernel (inj : Function.Injective T) (S : Module.End R H) (A : Submodule R H)
    (F : H →ₗ[R] E) (c : ∀ z, F (S z) = T (F z))
    (N : Submodule R H) (hN : ∀ z ∈ N, S z ∈ N) (d : ℕ)
    (st : states T (A.map F) (d+1) ≤ states T (A.map F) d)
    (test : ∀ z ∈ window S A (d+1), F z = 0 → z ∈ N) :
    ∀ n, ∀ z ∈ window S A n, F z = 0 → z ∈ N := by
  have comm (k : ℕ) (z : H) : F ((S^k) z) = (T^k) (F z) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,c,ih]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz ez
    by_cases hn : n ≤ d+1
    · exact test z (window_mono S A hn hz) ez
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ n by omega)
    rw [hb,window_add,Submodule.mem_sup] at hz
    obtain ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩ := hz
    rw [map_add,comm,add_eq_zero_iff_eq_neg] at ez
    have e : -F v ∈ states T (A.map F) (d+1) := by
      rw [states,Submodule.mem_comap,map_neg,← ez,← window_map T S A F c]
      exact ⟨_,hu,rfl⟩
    have e' := st e
    rw [states,Submodule.mem_comap,← window_map T S A F c] at e'
    obtain ⟨p,hp,ep⟩ := e'
    have small : u - S p ∈ N := by
      apply test
      · exact (window S A _).sub_mem hu ((window_mem S A d).mpr ⟨0,A.zero_mem,p,hp,zero_add _⟩)
      · rw [map_sub,c,ep,map_neg,map_neg,← mul_apply_eq_comp,← pow_succ',ez,sub_self]
    have rest : p + (S^d) v ∈ N := by
      apply ih (d+b) (by omega)
      · rw [window_add,Submodule.mem_sup]
        exact ⟨p,hp,_,⟨v,hv,rfl⟩,rfl⟩
      · rw [map_add,ep,comm,map_neg,neg_add_cancel]
    have total := N.add_mem small (hN _ rest)
    rw [map_add,← mul_apply_eq_comp,← pow_succ'] at total
    simpa only [← add_assoc, sub_add_cancel] using total

private theorem states_criterion (inj : Function.Injective T) {W : Submodule R E} {d : ℕ}
    (bound : states T U (d+1) ≤ W) :
    states T U (d+1) ≤ states T U d ↔
      window T U (d+1) ⊓ W.map (T^(d+1)) ≤ (window T U d).map T := by
  constructor
  · rintro le _ ⟨hu,x,_,rfl⟩
    refine ⟨(T^d) x, le (show x ∈ states T U (d+1) from hu), ?_⟩
    rw [pow_succ',mul_apply_eq_comp]
  · intro le x hx
    have he : (T^(d+1)) x ∈ (window T U d).map T := le ⟨hx, x, bound hx, rfl⟩
    obtain ⟨v,hv,ev⟩ := he
    rw [pow_succ',mul_apply_eq_comp] at ev
    change (T^d) x ∈ window T U d
    exact (inj ev) ▸ hv

private theorem elimination [IsNoetherianRing R] (inj : Function.Injective T)
    (S : Module.End R H) (A : Submodule R H) (F : H →ₗ[R] E) (c : ∀ z, F (S z) = T (F z))
    (N : Submodule R H) (hN : ∀ z ∈ N, S z ∈ N)
    (W : Submodule R E) (hw : Disjoint W (LinearMap.range T)) (fg : W.FG)
    (k : ℕ) (hk : A.map F ≤ window T W k) :
    (∀ n, ∀ z ∈ window S A n, F z = 0 → z ∈ N) ↔
    ∃ d : ℕ, (∀ z ∈ window S A (d+1), F z = 0 → z ∈ N) ∧
      window T (A.map F) (d+1) ⊓ (window T W k).map (T^(d+1)) ≤
        (window T (A.map F) d).map T := by
  have iff' (d : ℕ) := states_criterion T (A.map F) inj (W := window T W k) (d := d)
    (fun _ hx => cancel_window T inj W hw _ k (window_iter T (A.map F) hk (d+1) hx))
  constructor
  · intro h
    obtain ⟨d,hd⟩ := stable T (A.map F) inj W hw fg k hk
    exact ⟨d,h _,(iff' d).mp hd⟩
  · rintro ⟨d,ht,hd⟩
    exact bounded_kernel T inj S A F c N hN d ((iff' d).mpr hd) ht

section PolynomialWindow

variable {V : Type} [AddCommGroup V] [Module (Pol I) V]

/-- The subring of polynomials in the variables of `s`. -/
def scalars (s : List I) : Subring (Pol I) :=
  Subring.closure (MvPolynomial.X '' {i | i ∈ s})

/-- Polynomial rings in finitely many listed variables are Noetherian. -/
instance (s : List I) : IsNoetherianRing (scalars s) :=
  is_noetherian_subring_closure _ ((List.finite_toSet s).image _)

/-- Multiplication by the variable `i`, as a map over the polynomials in the variables of `s`. -/
def shift (s : List I) (i : I) : Module.End (scalars s) V where
  toFun x := (MvPolynomial.X i : Pol I) • x
  map_add' _ _ := smul_add _ _ _
  map_smul' c x := smul_comm (MvPolynomial.X i : Pol I) (c : Pol I) x

private theorem shift_iter (s : List I) (i : I) (n : ℕ) (x : V) :
    ((shift s i)^n) x = (MvPolynomial.X i ^ n : Pol I) • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_smul]; rfl

/-- Multiplication by a variable is injective on polynomial vectors. -/
theorem shift_inj (s : List I) (i : I) :
    Function.Injective (shift (V := Row I J) s i) := by
  intro x y he
  ext j : 1
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero i : (MvPolynomial.X i : Pol I) ≠ 0)
    (congrArg (fun w : Row I J => w j) he)

/-- A subgroup closed under the variables of `s` contains the span over them of its subsets. -/
theorem generated (s : List I) (D : Set V) (M : AddSubgroup V)
    (h : ∀ j ∈ s, ∀ x ∈ M, (MvPolynomial.X j : Pol I) • x ∈ M) (hD : D ⊆ M) :
    (Submodule.span (scalars s) D).toAddSubgroup ≤ M := by
  have closed (a : Pol I) (ha : a ∈ scalars s) : ∀ x ∈ M, a • x ∈ M := by
    induction ha using Subring.closure_induction with
    | mem a ha =>
      obtain ⟨j,hj,rfl⟩ := ha
      exact h j hj
    | zero => intros; simp
    | one => intro x hx; simpa
    | add _ _ _ _ e f => intro x hx; rw [add_smul]; exact M.add_mem (e _ hx) (f _ hx)
    | mul _ _ _ _ e f => intro x hx; rw [mul_smul]; exact e _ (f _ hx)
    | neg _ _ e => intro x hx; rw [neg_smul]; exact M.neg_mem (e _ hx)
  intro x hx
  change x ∈ Submodule.span (scalars s) D at hx
  induction hx using Submodule.span_induction with
  | mem _ h => exact hD h
  | zero => exact M.zero_mem
  | add _ _ _ _ e f => exact M.add_mem e f
  | smul a x _ e => exact closed a a.property x e

/-- Submodules over the polynomials in `s` are closed under the variables of `s`. -/
theorem shift_mem (s : List I) (j : I) (hj : j ∈ s) (U : Submodule (scalars s) V)
    (x : V) (hx : x ∈ U) : (MvPolynomial.X j : Pol I) • x ∈ U :=
  U.smul_mem (⟨_,Subring.subset_closure ⟨j,hj,rfl⟩⟩ : scalars s) hx

/-- The span over one more variable is the union of the windows of its multiplication map. -/
theorem window_span (s : List I) (i : I) (D : Set V) (x : V) :
    x ∈ Submodule.span (scalars (i :: s)) D ↔
      ∃ n, x ∈ window (shift s i) (Submodule.span (scalars s) D) n := by
  let T : Module.End (scalars s) V := shift s i
  let A := Submodule.span (scalars s) D
  let F := window T A
  let M : AddSubgroup V :=
    { carrier := {x | ∃ n, x ∈ F n}
      zero_mem' := ⟨0,(F 0).zero_mem⟩
      add_mem' := by
        rintro x y ⟨n,hx⟩ ⟨m,hy⟩
        exact ⟨max n m,(F _).add_mem (window_mono T A (le_max_left _ _) hx)
          (window_mono T A (le_max_right _ _) hy)⟩
      neg_mem' := by rintro x ⟨n,hx⟩; exact ⟨n,(F n).neg_mem hx⟩ }
  constructor
  · have clo : ∀ j ∈ i :: s, ∀ y ∈ M, (MvPolynomial.X j : Pol I) • y ∈ M := by
      rintro j hj y ⟨n,hy⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨n+1,(window_mem _ _ n).mpr ⟨0,A.zero_mem,y,hy,zero_add _⟩⟩
      · exact ⟨n,shift_mem s j hj (F n) y hy⟩
    have sub : D ⊆ M := by
      intro y hy
      exact ⟨1,(window_mem T A 0).mpr ⟨y,Submodule.subset_span hy,0,(F 0).zero_mem,by simp⟩⟩
    exact fun h => generated _ D M clo sub h
  · rintro ⟨n,hn⟩
    let B := Submodule.span (scalars (i :: s)) D
    have le : A.toAddSubgroup ≤ B.toAddSubgroup :=
      generated s D _ (fun j hj => shift_mem _ j (List.mem_cons_of_mem _ hj) B)
        (fun _ hy => Submodule.subset_span hy)
    induction n generalizing x with
    | zero => rw [window,Submodule.mem_bot] at hn; simp [hn]
    | succ n ih =>
      obtain ⟨u,hu,v,hv,rfl⟩ := (window_mem _ _ _).mp hn
      exact B.add_mem (le hu) (shift_mem _ i List.mem_cons_self B v (ih v hv))

section Slice
variable [DecidableEq I]

/-- Remove every occurrence of the variable `i` from a monomial. -/
def strip (i : I) (w : List I) := w.filter fun j => j != i

private theorem factor_mono (i : I) (w : List I) : mono w =
    MvPolynomial.X i ^ w.count i * mono (strip i w) := by
  induction w with
  | nil => simp [strip,mono]
  | cons j w ih =>
    rw [show mono (j :: w) = MvPolynomial.X j * mono w by simp [mono], ih]
    by_cases h : j = i
    · subst j
      simp [strip, pow_succ', mul_assoc]
    · simp [strip,mono,h,List.count_cons,mul_left_comm]

/-- The term's coordinate and monomial with `i` removed, taken with positive sign. -/
def thin (i : I) (z : Term I J) : VecCode I J := [(strip i z.1,z.2.1,true)]

/-- The span of the positive terms obtained by removing `i` from the monomials. -/
def slices (i : I) (s : List I) (ls : List (VecCode I J)) : Submodule (scalars s) (Row I J) :=
  Submodule.span (scalars s) (row '' {l | l ∈ ls.flatten.map (thin i)})

/-- When `i ∉ s`, the span of the stripped terms over the variables in `s` meets the
range of multiplication by `X i` only in zero. -/
theorem slices_disjoint (i : I) (s : List I) (hi : i ∉ s) (ls : List (VecCode I J)) :
    Disjoint (slices i s ls) (LinearMap.range (shift s i)) := by
  let f : Pol I →+* Pol I := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if j = i then 0 else MvPolynomial.X j)
  have fix (w : List I) : f (mono (strip i w)) = mono (strip i w) := by
    induction w with
    | nil => simp [mono,strip]
    | cons j w ih =>
      by_cases h : j = i
      · simpa [strip,h] using ih
      · rw [show mono (strip i (j :: w)) = MvPolynomial.X j * mono (strip i w) by
              simp [mono,strip,h],map_mul,ih]
        simp [f,h]
  let M : AddSubgroup (Row I J) :=
    { carrier := {z | ∀ j, f (z j) = z j}
      zero_mem' := by intro j; simp
      add_mem' := by intro a b ha hb j; rw [Finsupp.add_apply,map_add,ha j,hb j]
      neg_mem' := by intro a ha j; rw [Finsupp.neg_apply,map_neg,ha j] }
  have sub : (slices i s ls).toAddSubgroup ≤ M := by
    apply generated
    · intro j hj x hx a
      have ne : j ≠ i := fun h => hi (h ▸ hj)
      rw [Finsupp.smul_apply,smul_eq_mul,map_mul,hx a]
      simp [f,ne]
    · rintro _ ⟨l,hl,rfl⟩ a
      obtain ⟨⟨w,j,b⟩,_,rfl⟩ := List.mem_map.mp hl
      by_cases e : j = a <;> simp [thin,row,Finsupp.single_apply,e,fix]
  rw [Submodule.disjoint_def]
  rintro z hz ⟨v,rfl⟩
  ext j : 1
  have e := (show ∀ j, f (shift s i v j) = shift s i v j from sub hz) j
  rw [← e]
  change f ((MvPolynomial.X i : Pol I) * v j) = 0
  simp [f]

private theorem term_mem_window (s : List I) (i : I) (ls : List (VecCode I J))
    (z : Term I J) (hz : z ∈ ls.flatten) (d : ℕ) (hd : z.1.length < d) :
    row [z] ∈ window (shift s i) (slices i s ls) d := by
  let W := slices i s ls
  have hb : row (thin i z) ∈ W := Submodule.subset_span
    ⟨thin i z,List.mem_map_of_mem hz,rfl⟩
  have aux (n : ℕ) : ((shift s i) ^ n) (row (thin i z)) ∈ window (shift s i) W (n+1) := by
    induction n with
    | zero => rw [pow_zero]; exact (show W ≤ window (shift s i) W 1 from le_sup_left) hb
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact (window_mem _ _ _).mpr ⟨0,W.zero_mem,_,ih,zero_add _⟩
  have hle : z.1.count i + 1 ≤ d := Nat.succ_le_of_lt (lt_of_le_of_lt List.count_le_length hd)
  have he := window_mono (shift s i) W hle (aux _)
  rw [shift_iter] at he
  obtain ⟨w,j,b⟩ := z
  cases b
  · simpa [row,thin,Finsupp.smul_single,← factor_mono] using (window (shift s i) W d).neg_mem he
  · simpa [row,thin,Finsupp.smul_single,← factor_mono] using he

/-- If every monomial has fewer than `d` letters, the span of the codes lies in window `d`. -/
theorem slices_bound (s : List I) (i : I) (ls : List (VecCode I J))
    (d : ℕ) (hd : ∀ z ∈ ls.flatten, z.1.length < d) :
    Submodule.span (scalars s) (row '' {l | l ∈ ls}) ≤
      window (shift s i) (slices i s ls) d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,hl,rfl⟩
  have hh : ∀ z ∈ l, z ∈ ls.flatten := fun z hz => List.mem_flatten.mpr ⟨l,hl,hz⟩
  clear hl
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [show z :: l = [z] ++ l from rfl, row_add]
    have hz := hh z List.mem_cons_self
    exact Submodule.add_mem _ (term_mem_window s i ls z hz d (hd z hz))
      (ih fun a ha => hh a (List.mem_cons_of_mem _ ha))

end Slice
end PolynomialWindow

/-- A pair of vector codes. -/
abbrev PairCode (I J : Type) := VecCode I J × VecCode I J
/-- Pair codes to combine and target codes: an implication between spans. -/
abbrev Obligation (I J : Type) := List (PairCode I J) × List (VecCode I J)

/-- The pair of polynomial vectors of a pair code. -/
def pairRow (z : PairCode I J) : Row I J × Row I J := (row z.1,row z.2)

/-- The span over the polynomials in the variables of `s` of the images of the list. -/
def sp {D V : Type} [AddCommGroup V] [Module (Pol I) V] (s : List I) (f : D → V)
    (L : List D) := Submodule.span (scalars s) (f '' {z | z ∈ L})

/-- Combinations with first component zero have second component in the target span. -/
def implies (s t : List I) (q : Obligation I J) :=
  ∀ x ∈ sp s pairRow q.1, x.1 = 0 → x.2 ∈ sp t row q.2

/-- The images of a list under the maps `f j` for `j < n`. -/
def many {D : Type} (f : ℕ → D → D) (n : ℕ) (L : List D) :=
  (List.range n).flatMap fun j => L.map (f j)

/-- Multiply a code by the `n`-th power of the variable `i`. -/
def raise (i : I) (n : ℕ) (l : VecCode I J) := tr (List.replicate n i) l

private def raisePair (i : I) (n : ℕ) (z : PairCode I J) : PairCode I J :=
  (raise i n z.1,raise i n z.2)

private theorem sp_map {A D V V' : Type} [AddCommGroup V] [AddCommGroup V']
    [Module (Pol I) V] [Module (Pol I) V'] (s : List I) (f : A → V) (g : D → V')
    (h : A → D) (F : V →ₗ[scalars s] V') (e : ∀ z, F (f z) = g (h z)) (L : List A) :
    sp s g (L.map h) = (sp s f L).map F := by
  rw [sp,sp,Submodule.map_span]
  congr 1
  ext y
  simp [e]

/-- The span of a concatenation is the join of the spans. -/
theorem sp_add {D V : Type} [AddCommGroup V] [Module (Pol I) V] (s : List I)
    (f : D → V) (A B : List D) : sp s f (A ++ B) = sp s f A ⊔ sp s f B := by
  unfold sp
  rw [← Submodule.span_union,← Set.image_union]
  simp [Set.ofPred_or]

private theorem sp_many {D V : Type} [AddCommGroup V] [Module (Pol I) V] (s : List I) (f : D → V)
    (T : Module.End (scalars s) V) (g : ℕ → D → D) (e : ∀ n z, (T^n) (f z) = f (g n z))
    (L : List D) (n : ℕ) : sp s f (many g n L) = window T (sp s f L) n := by
  induction n with
  | zero => simp [sp,many,window]
  | succ n ih =>
    rw [show many g (n+1) L = many g n L ++ L.map (g n) by simp [many,List.range_succ],
      sp_add, ih,sp_map s f f (g n) (T^n) (e n), window_add T _ n 1]
    simp [window]

/-- The span of the raised copies of the codes is a window of the shift by `i`. -/
theorem row_many (s : List I) (i : I) (L : List (VecCode I J)) (n : ℕ) :
    sp s row (many (raise i) n L) = window (shift s i) (sp s row L) n :=
  sp_many s row _ _ (fun k z => by rw [shift_iter,raise,row_tr,mono_rep]) L n

private theorem pair_many (s : List I) (i : I) (L : List (PairCode I J)) (n : ℕ) :
    sp s pairRow (many (raisePair i) n L) = window (shift s i) (sp s pairRow L) n := by
  apply sp_many
  intro k z
  rw [shift_iter]
  simp [pairRow,raisePair,raise,mono_rep]

private theorem project (s : List I) (P : List (PairCode I J)) :
    (sp s pairRow P).map (LinearMap.fst (scalars s) (Row I J)
        (Row I J)) = sp s row (P.map Prod.fst) :=
  (sp_map s pairRow row Prod.fst _ (fun _ => rfl) _).symm

/-- The implication saying that the span of `A` meets the span of `B` inside that of `C`. -/
def overlap (A B C : List (VecCode I J)) : Obligation I J :=
  (A.map (fun l => (l,l)) ++ B.map (fun l => (l,[])), C)

/-- The overlap implication holds exactly when the two spans meet inside the third. -/
theorem overlap_iff (s : List I) (A B C : List (VecCode I J)) :
    implies s s (overlap A B C) ↔ sp s row A ⊓ sp s row B ≤ sp s row C := by
  let D : Row I J →ₗ[scalars s] Row I J × Row I J := LinearMap.id.prod LinearMap.id
  let E : Row I J →ₗ[scalars s] Row I J × Row I J := LinearMap.id.prod 0
  have eq : sp s pairRow (overlap A B C).1 = (sp s row A).map D ⊔ (sp s row B).map E := by
    unfold overlap
    rw [sp_add,sp_map s row pairRow (fun l => (l,l)) D (fun _ => rfl),
      sp_map s row pairRow (fun l => (l,[])) E (fun z => by simp [pairRow,E])]
  unfold implies
  rw [eq]
  constructor
  · intro h x hx
    have hx' : D x + E (-x) ∈ (sp s row A).map D ⊔ (sp s row B).map E :=
      Submodule.mem_sup.mpr ⟨_,⟨x,hx.1,rfl⟩,_,⟨-x,(sp s row B).neg_mem hx.2,rfl⟩,rfl⟩
    simpa [D,E,overlap] using h _ hx' (by simp [D,E])
  · intro h z hz h0
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    change x + y = 0 at h0
    have hb : x ∈ sp s row B := (eq_neg_of_add_eq_zero_left h0).symm ▸ (sp s row B).neg_mem hy
    simpa [D,E,overlap] using h (show x ∈ sp s row A ⊓ sp s row B from ⟨hx,hb⟩)

variable [DecidableEq I]

/-- One more than the total length of the monomials of a list of codes. -/
def width (L : List (VecCode I J)) := (L.flatten.map fun z => z.1.length).sum + 1

private def stateCheck (i : I) (P : List (PairCode I J)) (d : ℕ) : Obligation I J :=
  let L := P.map Prod.fst
  let W := L.flatten.map (thin i)
  overlap (many (raise i) (d+1) L)
    ((many (raise i) (width L) W).map (raise i (d+1)))
    ((many (raise i) d L).map (raise i 1))

private theorem state_check_iff (s : List I) (i : I) (P : List (PairCode I J)) (d : ℕ) :
    let L := P.map Prod.fst
    implies s s (stateCheck i P d) ↔
      window (shift s i) (sp s row L) (d+1) ⊓
        (window (shift s i) (slices i s L) (width L)).map ((shift s i)^(d+1)) ≤
        (window (shift s i) (sp s row L) d).map (shift s i) := by
  have eq (n : ℕ) (L : List (VecCode I J)) : sp s row (L.map (raise i n)) =
      (sp s row L).map ((shift s i)^n) :=
    sp_map s row row _ _ (fun z => by rw [shift_iter,raise,row_tr,mono_rep]) L
  simp only [stateCheck,overlap_iff,eq,row_many,pow_one]
  exact Iff.rfl

private theorem implication_step (s t : List I) (i : I) (hi : i ∉ s)
    (incl : ∀ a ∈ i :: s, a ∈ t) (q : Obligation I J) :
    implies (i :: s) t q ↔
      ∃ d : ℕ, implies s t (many (raisePair i) (d+1) q.1,
          q.2) ∧ implies s s (stateCheck i q.1 d) := by
  let V := Row I J
  let Y := sp t row q.2
  have le : scalars s ≤ scalars t := Subring.closure_mono
    (Set.image_mono (fun a ha => incl a (List.mem_cons_of_mem _ ha)))
  let N : Submodule (scalars s) (V × V) :=
    { carrier := {z | z.2 ∈ Y}
      add_mem' := fun hx hy => Y.add_mem hx hy
      zero_mem' := Y.zero_mem
      smul_mem' := fun r _ hz => Y.smul_mem (⟨r,le r.property⟩ : scalars t) hz }
  let S : Module.End (scalars s) (V × V) := shift s i
  let T : Module.End (scalars s) V := shift s i
  let F := LinearMap.fst (scalars s) V V
  let A := sp s pairRow q.1
  let L := q.1.map Prod.fst
  have hb : A.map F ≤ window T (slices i s L) (width L) := by
    rw [show A.map F = sp s row L from project s q.1]
    apply slices_bound
    intro z hz
    exact Nat.lt_succ_of_le (List.single_le_sum (fun n _ => Nat.zero_le n) _
      (List.mem_map_of_mem (f := fun z : Term I J => z.1.length) hz))
  have hfg : (slices i s L).FG := Submodule.fg_span ((List.finite_toSet _).image _)
  have e := elimination T (shift_inj s i) S A F (fun _ => rfl) N
    (fun z hz => shift_mem t i (incl i List.mem_cons_self) Y z.2 hz) (slices i s L)
    (slices_disjoint i s hi L) hfg (width L) hb
  refine Iff.trans ?_ (Iff.trans e ?_)
  · constructor
    · intro h n x hx hx'
      exact h x ((window_span s i _ x).mpr ⟨n,hx⟩) hx'
    · intro h x hx hx'
      obtain ⟨n,hn⟩ := (window_span s i _ x).mp hx
      exact h n x hn hx'
  · refine exists_congr fun d => and_congr ?_ ?_
    · simp only [implies,pair_many]
      exact Iff.rfl
    · rw [show A.map F = sp s row L from project s q.1]
      exact (state_check_iff s i q.1 d).symm

section RecursiveStep
variable [Finite I] [Primcodable I] [Primcodable J]

/-- The list `many f` is primitive recursive when `f` is. -/
theorem many_rec {D : Type} [Primcodable D] {f : ℕ → D → D} (hf : Primrec₂ f) :
    Primrec₂ (many f) := by
  open Primrec in
    exact (list_flatMap (list_range.comp fst) (list_map (snd.comp fst)
      (hf.comp (snd.comp fst) snd).to₂).to₂).to₂

/-- For finite `I` and primitively codable `I, J`, raising codes by powers of a fixed
variable is primitive recursive. -/
theorem raise_rec (i : I) : Primrec₂ (raise (J := J) i) := by
  have hr : Primrec (fun n : ℕ => List.replicate n i) := by
    open Primrec in
      refine (nat_rec' (h := fun _ z => i :: z.2) .id (const [])
        (list_cons.comp (const i) (snd.comp snd)).to₂).of_eq fun n => ?_
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ]; exact congrArg (List.cons i) ih
  exact (tr_rec.comp (hr.comp Primrec.fst) Primrec.snd).to₂

private theorem raise_pair_rec (i : I) : Primrec₂ (raisePair (J := J) i) := by
  open Primrec in
    exact (((raise_rec i).comp fst (fst.comp snd)).pair
      ((raise_rec i).comp fst (snd.comp snd))).to₂

/-- For finite `I` and primitively codable `I, J`, removing a fixed variable from a term
and giving it positive sign is primitive recursive. -/
theorem thin_rec (i : I) : Primrec (thin (J := J) i) := by
  have e (w : List I) : strip i w = w.flatMap (fun j => if j = i then [] else [j]) := by
    induction w with
    | nil => simp [strip]
    | cons j w ih =>
      unfold strip at *
      by_cases h : j = i <;> simp [h,ih]
  have hs : Primrec (strip i) := by
    open Primrec in
      exact (list_flatMap .id ((dom_finite (fun j => if j = i then [] else [j])).comp₂
        Primrec₂.right)).of_eq fun w => (e w).symm
  open Primrec in
    exact list_cons.comp ((hs.comp fst).pair ((fst.comp snd).pair (const true))) (const [])

/-- For finite `I` and primitively codable `I, J`, the width of a list of codes is
primitive recursive. -/
theorem width_rec : Primrec (width (I := I) (J := J)) := by
  open Primrec in
    exact succ.comp (list_sum (list_map list_flatten ((list_length.comp fst).comp₂ Primrec₂.right)))

/-- For finite `I` and primitively codable `I, J`, if three lists of codes depend primitive
recursively on a common input, so does the code of their overlap implication. -/
theorem overlap_rec {D : Type} [Primcodable D] {a b c : D → List (VecCode I J)}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun z => overlap (a z) (b z) (c z) := by
  open Primrec in
    exact (list_append.comp (list_map ha (snd.pair snd).to₂)
      (list_map hb (snd.pair (const [])).to₂)).pair hc

private theorem state_rec (i : I) : Primrec₂ (stateCheck (J := J) i) := by
  let L (z : List (PairCode I J) × ℕ) := z.1.map Prod.fst
  have hl : Primrec L := Primrec.list_map .fst (Primrec.fst.comp₂ Primrec₂.right)
  have hW : Primrec (fun z => (L z).flatten.map (thin i)) :=
    Primrec.list_map (Primrec.list_flatten.comp hl) ((thin_rec i).comp₂ Primrec₂.right)
  have mm := many_rec (raise_rec (J := J) i)
  open Primrec in
    exact (overlap_rec (mm.comp (succ.comp snd) hl)
      (list_map (mm.comp (width_rec.comp hl) hW)
        ((raise_rec i).comp (succ.comp (snd.comp fst)) snd).to₂)
      (list_map (mm.comp snd hl) ((raise_rec i).comp (const 1) snd).to₂)).to₂

/-- For finite `I` and primitively codable `I, J`, if `implies [] t` is r.e. for every
`t`, then `implies s t` is r.e. for duplicate-free `s` with all entries in `t`. -/
theorem implication_RE
    (base : ∀ t : List I, REPred (implies (J := J) [] t))
    (s : List I) (hs : s.Nodup) (t : List I) (incl : ∀ a ∈ s, a ∈ t) :
    REPred (implies (J := J) s t) := by
  induction s generalizing t with
  | nil => exact base t
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    let f (z : Obligation I J × ℕ) : Obligation I J := (many (raisePair i) (z.2+1) z.1.1,z.1.2)
    have hf : Primrec f := by
      open Primrec in
        exact ((many_rec (raise_pair_rec (J := J) i)).comp (succ.comp snd) (fst.comp fst)).pair
          (snd.comp fst)
    let g (z : Obligation I J × ℕ) := stateCheck i z.1.1 z.2
    have hg : Primrec g := (state_rec i).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    let P (q : Obligation I J) (d : ℕ) := implies s t (f (q,d)) ∧ implies s s (g (q,d))
    have h := MetaMathlibExt.REPred.and (pull (ih hs t (fun a ha => incl a
      (List.mem_cons_of_mem _ ha))) hf) (pull (ih hs s fun _ ha => ha) hg)
    exact (MetaMathlibExt.REPred.exists (R := P) (h.of_eq fun z => Iff.rfl)).of_eq
      fun q => (implication_step s t i hi incl q).symm

end RecursiveStep

end Eliminate

end ExtraVariable

end OrbitReduction

end

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal
