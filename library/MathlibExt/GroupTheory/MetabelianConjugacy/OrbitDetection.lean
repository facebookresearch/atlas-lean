/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianConjugacy.ModuleOrbits
import MathlibExt.RingTheory.Jacobson.CharZeroFiniteType

/-!
# Finite detection of nonmembership and an extra variable for orbit problems

For finite, primitively codable variable and coordinate types, nonmembership of a coded
vector in a coded span is recursively enumerable. An extra variable can represent a scalar
on a given vector when testing freeness.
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

namespace Detection

private theorem finite_field (F : Type) [Field F] [Algebra ℤ F] [Algebra.FiniteType ℤ F] :
    Finite F := by
  have hj : IsJacobsonRing ℤ := Int.isJacobsonRing
  have hfin := finite_of_finite_type_of_isJacobsonRing ℤ F
  have hint : Algebra.IsIntegral ℤ F := Algebra.IsIntegral.of_finite ℤ F
  have h := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ F
  obtain ⟨z,hz,hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ring.ne_bot_of_isMaximal_of_not_isField h Int.not_isField)
  refine @Module.finite_of_fg_torsion F _ (Algebra.toModule (R := ℤ) (A := F)) hfin ?_
  intro x
  refine ⟨⟨z,mem_nonZeroDivisors_of_ne_zero hz'⟩, ?_⟩
  exact (Algebra.smul_def z x).trans (by rw [RingHom.mem_ker.mp hz, zero_mul])

private theorem finite_detect [Finite I] [Module.Finite (Pol I) B] {x : B} (hx : x ≠ 0) :
    ∃ N : Submodule (Pol I) B, Finite (B ⧸ N) ∧ x ∉ N := by
  let ann : Ideal (Pol I) := (LinearMap.toSpanSingleton (Pol I) B x).ker
  have hne : ann ≠ ⊤ := by
    intro h
    have he : (1 : Pol I) ∈ ann := by rw [h]; trivial
    exact hx (by simpa [ann] using he)
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal ann hne
  have hnot : x ∉ (⨅ k : ℕ, m ^ k • ⊤ : Submodule (Pol I) B) := by
    intro he
    obtain ⟨r,hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).mp he
    have ha : 1 - (r : Pol I) ∈ ann := by
      change (1 - (r : Pol I)) • x = 0
      rw [sub_smul, one_smul, hr, sub_self]
    exact hm.ne_top (m.eq_top_iff_one.mpr (by simpa using m.add_mem (le ha) r.property))
  rw [Submodule.mem_iInf] at hnot
  push Not at hnot
  obtain ⟨k,hk⟩ := hnot
  let _ := Ideal.Quotient.field m
  have := finite_field (Pol I ⧸ m)
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian m) k
  exact ⟨_, Submodule.finite_quotient_smul (m ^ k) (IsNoetherian.noetherian ⊤), hk⟩

private abbrev Table (I J : Type) := List ℕ × ℕ × List (ℕ × ℕ) ×
  List ((ℕ × ℕ) × ℕ) × List ((I × ℕ) × ℕ) × List (J × ℕ)

section Tables
variable [DecidableEq I] [DecidableEq J]

private def get {U : Type} [DecidableEq U] (l : List (U × ℕ)) (u : U) := (l.lookup u).getD 0

private def minus (t : Table I J) (n : ℕ) := get t.2.2.1 n
private def plus (t : Table I J) (n m : ℕ) := get t.2.2.2.1 (n,m)
private def op (t : Table I J) (i : I) (n : ℕ) := get t.2.2.2.2.1 (i,n)
private def seed (t : Table I J) (j : J) := get t.2.2.2.2.2 j

private def valid (t : Table I J) : Prop :=
  t.2.1 ∈ t.1 ∧ (∀ j, seed t j ∈ t.1) ∧
  ∀ a ∈ t.1, minus t a ∈ t.1 ∧ plus t t.2.1 a = a ∧ plus t (minus t a) a = t.2.1 ∧
    (∀ i, op t i a ∈ t.1 ∧ ∀ j, op t i (op t j a) = op t j (op t i a)) ∧
    ∀ b ∈ t.1, plus t a b ∈ t.1 ∧ plus t a b = plus t b a ∧
      (∀ i, op t i (plus t a b) = plus t (op t i a) (op t i b)) ∧
      ∀ c ∈ t.1, plus t (plus t a b) c = plus t a (plus t b c)

private def runTerm (t : Table I J) (z : Term I J) : ℕ :=
  let a := z.1.foldr (op t) (seed t z.2.1)
  cond z.2.2 a (minus t a)

private def run (t : Table I J) (l : VecCode I J) := (l.map (runTerm t)).foldr (plus t) t.2.1

private theorem mod_of_commuting {D : Type} [AddCommGroup D] (T : I → AddMonoid.End D)
    (h : ∀ i j, Commute (T i) (T j)) :
    ∃ _ : Module (Pol I) D, ∀ i : I, ∀ a : D, (MvPolynomial.X i : Pol I) • a = T i a := by
  let R := Subring.closure (Set.range T)
  have hc : IsMulCommutative R := Subring.isMulCommutative_closure (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact h i j)
  let _ : CommRing R := { (inferInstance : Ring R) with mul_comm := isMulCommutative_iff.mp hc }
  let e : Pol I →+* R := MvPolynomial.eval₂Hom (Int.castRingHom _)
    fun i => ⟨T i,Subring.subset_closure ⟨i,rfl⟩⟩
  let _ := Module.compHom D (R.subtype.comp e)
  refine ⟨inferInstance, fun i a => ?_⟩
  change R.subtype (e (MvPolynomial.X i)) a = _
  simp [e]

private theorem table_eval {D : Type} [AddCommGroup D] [Module (Pol I) D]
    (v : J → D) (inj : D → ℕ) (t : Table I J) (hz : t.2.1 = inj 0)
    (hs : ∀ j, seed t j = inj (v j)) (hn : ∀ d, minus t (inj d) = inj (-d))
    (ha : ∀ d e, plus t (inj d) (inj e) = inj (d+e))
    (ht : ∀ i d, op t i (inj d) = inj ((MvPolynomial.X i : Pol I) • d)) (l : VecCode I J) :
    run t l = inj (Finsupp.linearCombination (Pol I) v (row l)) := by
  have hw (j : J) (w : List I) : w.foldr (op t) (seed t j) = inj (mono w • v j) := by
    induction w with
    | nil => simp [mono, hs]
    | cons i w ih => rw [List.foldr_cons, ih, ht, ← mul_smul]; simp [mono]
  induction l with
  | nil => simp [run, hz]
  | cons z l ih =>
    obtain ⟨w,j,b⟩ := z
    change plus t (runTerm t (w,j,b)) (run t l) = _
    rw [row_cons, map_add, ih, Finsupp.linearCombination_single]
    cases b <;> simp only [runTerm, hw, Bool.cond_true, Bool.cond_false, neg_smul, hn, ha]

private theorem sound (t : Table I J) (h : valid t) :
    ∃ (D : Type) (_ : AddCommGroup D) (_ : Module (Pol I) D) (v : J → D),
      ∀ l, run t l = t.2.1 ↔ Finsupp.linearCombination (Pol I) v (row l) = 0 := by
  let D := {n : ℕ // n ∈ t.1}
  obtain ⟨hz,hv,h⟩ := h
  let _ : Zero D := ⟨⟨t.2.1,hz⟩⟩
  let _ : Add D := ⟨fun a b => ⟨plus t a b,((h a a.property).2.2.2.2 b b.property).1⟩⟩
  let _ : Neg D := ⟨fun a => ⟨minus t a,(h a a.property).1⟩⟩
  let _ : AddCommGroup D :=
    { zero_add := fun a => Subtype.ext (h a a.property).2.1
      add_zero := fun a => Subtype.ext (((h a a.property).2.2.2.2 _ hz).2.1.trans
          (h a a.property).2.1)
      neg_add_cancel := fun a => Subtype.ext (h a a.property).2.2.1
      add_comm := fun a b => Subtype.ext ((h a a.property).2.2.2.2 b b.property).2.1
      add_assoc := fun a b c =>
        Subtype.ext (((h a a.property).2.2.2.2 b b.property).2.2.2 c c.property)
      nsmul := nsmulRec
      zsmul := zsmulRec }
  let T : I → AddMonoid.End D := fun i => AddMonoidHom.mk'
    (fun a => ⟨op t i a,((h a a.property).2.2.2.1 i).1⟩)
    (fun a b => Subtype.ext (((h a a.property).2.2.2.2 b b.property).2.2.1 i))
  have hc (i j : I) : Commute (T i) (T j) :=
    AddMonoidHom.ext fun a => Subtype.ext (((h a a.property).2.2.2.1 i).2 j)
  obtain ⟨modD, hop⟩ := mod_of_commuting T hc
  let v : J → D := fun j => ⟨seed t j,hv j⟩
  refine ⟨D,inferInstance,modD,v,fun l => ?_⟩
  rw [table_eval v (fun a => a.val) t rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun i d => by rw [hop]; rfl)]
  exact ⟨fun e => Subtype.ext e, fun e => by rw [e]; rfl⟩

private theorem tabulate {U V : Type} [Finite U] [DecidableEq V] (idx : U → V)
    (hi : Function.Injective idx) (f : U → ℕ) :
    ∃ l : List (V × ℕ), ∀ u, get l (idx u) = f u := by
  classical
  let _ := Fintype.ofFinite U
  let key (u : U) := (idx u, f u)
  have h (l : List U) (u : U) (hu : u ∈ l) : (l.map key).lookup (idx u) = some (f u) := by
    induction l with
    | nil => simp at hu
    | cons v l ih =>
      by_cases e : u = v
      · subst u; simp [key]
      · have ene : idx u ≠ idx v := fun he => e (hi he)
        rw [List.map_cons]
        have hbe : (idx u == idx v) = false := by simpa using ene
        simp only [List.lookup, key, hbe]
        exact ih ((List.mem_cons.mp hu).resolve_left e)
  refine ⟨Finset.univ.toList.map key, fun u => ?_⟩
  rw [get, h _ _ (by simp)]
  rfl

private theorem complete [Finite I] [Finite J] {D : Type} [AddCommGroup D] [Module (Pol I) D]
    [Finite D] (v : J → D) : ∃ t : Table I J, valid t ∧
      ∀ l, run t l = t.2.1 ↔ Finsupp.linearCombination (Pol I) v (row l) = 0 := by
  classical
  let _ := Fintype.ofFinite D
  let f (a : D) := (Fintype.equivFin D a).val
  have hi : Function.Injective f := Fin.val_injective.comp (Fintype.equivFin D).injective
  obtain ⟨n,hn⟩ := tabulate f hi (fun a => f (-a))
  obtain ⟨p,hp⟩ := tabulate (Prod.map f f) (hi.prodMap hi) (fun z => f (z.1 + z.2))
  obtain ⟨o,ho⟩ := tabulate (Prod.map (id : I → I) f) (Function.injective_id.prodMap hi)
    (fun z => f ((MvPolynomial.X z.1 : Pol I) • z.2))
  obtain ⟨g,hg⟩ := tabulate (id : J → J) Function.injective_id (fun j => f (v j))
  let t : Table I J := (Finset.univ.toList.map f, f 0, n, p, o, g)
  have fs (j : J) : seed t j = f (v j) := hg j
  have fn (x : D) : minus t (f x) = f (-x) := hn x
  have fp (x y : D) : plus t (f x) (f y) = f (x+y) := hp (x,y)
  have fo (i : I) (x : D) : op t i (f x) = f ((MvPolynomial.X i : Pol I) • x) := ho (i,x)
  have fm (x : D) : f x ∈ t.1 := List.mem_map.mpr ⟨x,by simp,rfl⟩
  have pre (a : ℕ) (ha : a ∈ t.1) : ∃ d, f d = a := by
    obtain ⟨d,_,ed⟩ := List.mem_map.mp ha
    exact ⟨d,ed⟩
  have fz : t.2.1 = f 0 := rfl
  refine ⟨t,⟨fm 0,fun j => by rw [fs]; exact fm _,?_⟩,fun l => ?_⟩
  · intro a ha
    obtain ⟨a,rfl⟩ := pre a ha
    refine ⟨by rw [fn]; exact fm _, by rw [fz,fp,zero_add], by rw [fn,fp,neg_add_cancel,fz],?_,?_⟩
    · intro i
      refine ⟨by rw [fo]; exact fm _, fun j => ?_⟩
      simp only [fo]
      rw [smul_comm]
    · intro b hb
      obtain ⟨b,rfl⟩ := pre b hb
      refine ⟨by rw [fp]; exact fm _, by rw [fp,fp,add_comm], ?_, ?_⟩
      · intro i; simp only [fp,fo,smul_add]
      · intro c hc
        obtain ⟨c,rfl⟩ := pre c hc
        simp only [fp,add_assoc]
  · rw [table_eval v f t fz fs fn fp fo, fz]
    exact hi.eq_iff

private theorem finite_iff [Finite I] [Finite J] (l : VecCode I J) (rs : List (VecCode I J)) :
    row l ∉ Submodule.span (Pol I) (row '' {w | w ∈ rs}) ↔
      ∃ t : Table I J, valid t ∧ run t l ≠ t.2.1 ∧ ∀ w ∈ rs, run t w = t.2.1 := by
  let N := Submodule.span (Pol I) (row '' {w | w ∈ rs})
  constructor
  · intro hn
    have hx : N.mkQ (row l) ≠ 0 := mt (Submodule.Quotient.mk_eq_zero _).mp hn
    obtain ⟨S,hs,he⟩ := finite_detect (I := I) hx
    let f := S.mkQ.comp N.mkQ
    let v (j : J) := f (Finsupp.single j (1 : Pol I))
    have ef : Finsupp.linearCombination (Pol I) v = f := by
      ext j
      simp [v]
    obtain ⟨t,ht,hv⟩ := complete (I := I) v
    rw [ef] at hv
    refine ⟨t,ht,mt (hv l).mp (mt (Submodule.Quotient.mk_eq_zero _).mp he),fun w hw => ?_⟩
    have hw' : N.mkQ (row w) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.subset_span ⟨w,hw,rfl⟩)
    exact (hv w).mpr (by simp [f,hw'])
  · rintro ⟨t,ht,hl,hs⟩ hmem
    obtain ⟨D,g,m,v,hv⟩ := sound t ht
    have le : N ≤ (Finsupp.linearCombination (Pol I) v).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,hw,rfl⟩
      exact (hv w).mp (hs w hw)
    exact hl ((hv l).mpr (le hmem))

section Check
variable [Primcodable I] [Primcodable J]
variable {U V : Type} [Primcodable U] [Primcodable V]

private theorem get_rec [DecidableEq V] : Primrec₂ (get (U := V)) := by
  open Primrec in
    exact (option_getD.comp (listLookup.comp snd fst) (const 0)).to₂

private theorem negT {f : U → Table I J} {x : U → ℕ} (hf : Primrec f) (hx : Primrec x) :
    Primrec fun u => minus (f u) (x u) :=
  get_rec.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hf))) hx

private theorem addT {f : U → Table I J} {x y : U → ℕ} (hf : Primrec f) (hx : Primrec x)
    (hy : Primrec y) :
    Primrec fun u => plus (f u) (x u) (y u) := by
  open Primrec in
    exact get_rec.comp (fst.comp (snd.comp (snd.comp (snd.comp hf)))) (hx.pair hy)

private theorem opT {f : U → Table I J} {i : U → I} {x : U → ℕ} (hf : Primrec f) (hi : Primrec i)
    (hx : Primrec x) : Primrec fun u => op (f u) (i u) (x u) := by
  open Primrec in
    exact get_rec.comp (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hf))))) (hi.pair hx)

private theorem seedT {f : U → Table I J} {i : U → J} (hf : Primrec f) (hi : Primrec i) :
    Primrec fun u => seed (f u) (i u) := by
  open Primrec in
    exact get_rec.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hf))))) hi

private theorem inT {f : U → Table I J} {x : U → ℕ} (hf : Primrec f) (hx : Primrec x) :
    PrimrecPred fun u => x u ∈ (f u).1 := by
  have h : PrimrecRel (fun a b : ℕ => a = b) := Primrec.eq
  exact (h.exists_mem_list.comp (Primrec.fst.comp hf) hx).of_eq fun u => by simp

private theorem allT {P : U → V → Prop} {l : U → List V} (hl : Primrec l)
    (h : PrimrecPred (fun z : U × V => P z.1 z.2)) : PrimrecPred (fun u => ∀ v ∈ l u, P u v) := by
  have hr : PrimrecRel P := h
  exact hr.swap.forall_mem_list.comp hl .id

private theorem allF [Finite V] {P : U → V → Prop}
    (h : PrimrecPred (fun z : U × V => P z.1 z.2)) : PrimrecPred (fun u => ∀ v, P u v) := by
  classical
  let _ := Fintype.ofFinite V
  exact (allT (P := P) (Primrec.const (Finset.univ : Finset V).toList) h).of_eq fun u => by simp

private theorem valid_rec [Finite I] [Finite J] : PrimrecPred (valid (I := I) (J := J)) := by
  unfold valid
  open Primrec in
    refine (inT .id (fst.comp snd)).and (PrimrecPred.and (allF ?_) (allT fst ?_))
    · exact inT fst (seedT fst snd)
    · refine (inT fst (negT fst snd)).and (PrimrecPred.and ?_ (PrimrecPred.and ?_
        (PrimrecPred.and (allF ?_) (allT (fst.comp fst) ?_))))
      · exact Primrec.eq.comp (addT fst (fst.comp (snd.comp fst)) snd) snd
      · exact Primrec.eq.comp (addT fst (negT fst snd) snd) (fst.comp (snd.comp fst))
      · refine (inT (fst.comp fst) (opT (fst.comp fst) snd (snd.comp fst))).and (allF ?_)
        have ht : Primrec (fun z : ((Table I J × ℕ) × I) × I => z.1.1.1) :=
          fst.comp (fst.comp fst)
        exact Primrec.eq.comp (opT ht (snd.comp fst) (opT ht snd (snd.comp (fst.comp fst))))
          (opT ht snd (opT ht (snd.comp fst) (snd.comp (fst.comp fst))))
      · have ht : Primrec (fun z : (Table I J × ℕ) × ℕ => z.1.1) := fst.comp fst
        refine (inT ht (addT ht (snd.comp fst) snd)).and (PrimrecPred.and ?_
          (PrimrecPred.and (allF ?_) (allT (fst.comp ht) ?_)))
        · exact Primrec.eq.comp (addT ht (snd.comp fst) snd) (addT ht snd (snd.comp fst))
        · exact Primrec.eq.comp (opT (ht.comp fst) snd
            (addT (ht.comp fst) (snd.comp (fst.comp fst)) (snd.comp fst)))
            (addT (ht.comp fst) (opT (ht.comp fst) snd (snd.comp (fst.comp fst)))
              (opT (ht.comp fst) snd (snd.comp fst)))
        · exact Primrec.eq.comp (addT (ht.comp fst)
            (addT (ht.comp fst) (snd.comp (fst.comp fst)) (snd.comp fst)) snd)
            (addT (ht.comp fst) (snd.comp (fst.comp fst)) (addT (ht.comp fst) (snd.comp fst) snd))

private theorem termT : Primrec₂ (runTerm (I := I) (J := J)) := by
  have h : Primrec (fun z : Table I J × Term I J => z.2.1.foldr (op z.1) (seed z.1 z.2.2.1)) := by
    open Primrec in
      exact list_foldr (h := fun (z : Table I J × Term I J) (a : I × ℕ) => op z.1 a.1 a.2)
        (fst.comp snd) (seedT fst (fst.comp (snd.comp snd)))
        (opT (fst.comp fst) (fst.comp snd) (snd.comp snd)).to₂
  open Primrec in exact (Primrec.cond (snd.comp (snd.comp snd)) h (negT fst h)).to₂

private theorem runT : Primrec₂ (run (I := I) (J := J)) := by
  open Primrec in
    exact (list_foldr (h := fun (z : Table I J × VecCode I J) (a : ℕ × ℕ) => plus z.1 a.1 a.2)
      (list_map snd (termT.comp (fst.comp fst) snd).to₂) (fst.comp (snd.comp fst))
      (addT (fst.comp fst) (fst.comp snd) (snd.comp snd)).to₂).to₂

/-- For finite, primitively codable `I, J`, nonmembership in a coded span of polynomial
vectors is r.e. -/
theorem negative_mem_RE [Finite I] [Finite J] :
    REPred fun p : VecCode I J × List (VecCode I J) =>
      row p.1 ∉ Submodule.span (Pol I) (row '' {l | l ∈ p.2}) := by
  let P (p : VecCode I J × List (VecCode I J)) (t : Table I J) :=
    valid t ∧ run t p.1 ≠ t.2.1 ∧ ∀ w ∈ p.2, run t w = t.2.1
  have hp : PrimrecRel P := by
    open Primrec in
      exact (valid_rec.comp snd).and
        ((Primrec.eq.comp (runT.comp snd (fst.comp fst)) (fst.comp (snd.comp snd))).not.and
          (allT (snd.comp fst) (Primrec.eq.comp (runT.comp (snd.comp fst) snd)
            (fst.comp (snd.comp (snd.comp fst))))))
  exact (MetaMathlibExt.REPred.exists (R := P) hp.computablePred.to_re).of_eq
    fun p => (finite_iff p.1 p.2).symm

end Check
end Tables

end Detection

/-- No positive power of the scalar `r` returns the first vector’s class modulo `K` and
the coded relations along `s`. -/
def larger (s : List I) (q : Query I J) (r : Scalar I) : Prop :=
  ∀ k : ℕ, ¬ moves s (value K q.2.2 q.1)
    (scalar r ^ (k+1) • value K q.2.2 q.1)

/-- For finite, primitively codable `I, J` and finitely generated `K`, nonvanishing of
the first class of a query is r.e. -/
theorem nonzero_direct [Finite I] [Finite J] [Primcodable I] [Primcodable J] (hK : K.FG) :
    REPred (fun q : Query I J => value K q.2.2 q.1 ≠ 0) := by
  classical
  obtain ⟨rs,hrs⟩ := fixed_rows K hK
  let f (q : Query I J) := (q.1, q.2.2 ++ rs)
  have hf : Primrec f := by
    open Primrec in exact fst.pair (list_append.comp (snd.comp snd) (const rs))
  refine (pull (Detection.negative_mem_RE (I := I) (J := J)) hf).of_eq fun q => ?_
  have he : row '' {z | z ∈ q.2.2 ++ rs} =
      row '' {z | z ∈ q.2.2} ∪ row '' {z | z ∈ rs} := by
    rw [← Set.image_union]; simp [Set.setOf_or]
  simp only [f,he,Submodule.span_union,hrs]
  exact not_congr (Submodule.Quotient.mk_eq_zero (relations K q.2.2)).symm

/-- Modulo `K` and the coded relations, the first class is a polynomial multiple of its
product with the scalar `r`. -/
def invertibleAt (q : Query I J) (r : Scalar I) :=
  multiple K (applyScalar r q.1,q.1,q.2.2)

/-- When every variable has a monomial inverse modulo `K`, if the first class is not a
multiple of its product with `r`, no positive power of `r` returns it along `s`. -/
theorem larger_of_nonunit
    (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (s : List I) (q : Query I J) (r : Scalar I) (hn : ¬ invertibleAt K q r) :
    larger K s q r := by
  intro k hm
  have he : reachable K s (powerCode (r,q.1) (k+1),q.1,q.2.2) := by
    unfold reachable
    simp only [value, power_eval, map_smul]
    exact symm hm
  obtain ⟨a,ha⟩ := moves_multiple K hu s _ he
  apply hn
  refine ⟨a * scalar r ^ k,?_⟩
  simp only [value, scalar_eval, power_eval, map_smul, pow_succ, mul_smul] at ha ⊢
  exact ha

namespace ExtraVariable

-- Forget all but the original variables, or specialize the new variable to a polynomial.
/-- Read a vector code over the variables `I` as one over `Option I`. -/
def up (l : VecCode I J) : VecCode (Option I) J := l.map fun z => (z.1.map some,z.2)

/-- Reading codes over the extended variables is primitive recursive. -/
theorem up_rec [Primcodable I] [Primcodable J] : Primrec (up (I := I) (J := J)) := by
  open Primrec in
    exact list_map .id (to₂ ((list_map (fst.comp snd) (option_some.comp₂ Primrec₂.right)).pair
      (snd.comp snd)))

/-- The relation making the extra variable act like `r` on the first vector. -/
def joinVar (q : Query I J) (r : Scalar I) : VecCode (Option I) J :=
  tr [none] (up q.1) ++ negRow (up (applyScalar r q.1))

/-- The joined relation code is primitive recursive. -/
theorem join_rec [Primcodable I] [Primcodable J] : Primrec₂ (joinVar (I := I) (J := J)) := by
  open Primrec in
    exact (list_append.comp (tr_rec.comp (const [none]) (up_rec.comp (fst.comp fst)))
      (neg_rec.comp (up_rec.comp (applyScalar_rec.comp snd (fst.comp fst))))).to₂

variable {D : Type} [AddCommGroup D] [Module (Pol (Option I)) D]

private def incl : Pol I →+* Pol (Option I) := (MvPolynomial.rename some).toRingHom

private theorem incl_mono (w : List I) : incl (mono w) = mono (w.map some) := by
  induction w with
  | nil => simp [mono]
  | cons i w ih =>
    rw [show mono (i :: w) = MvPolynomial.X i * mono w by simp [mono], map_mul, ih]
    simp [incl, mono]

private theorem up_eval (v : J → D) (l : VecCode I J) :
    let _ := Module.compHom D (incl (I := I))
    Finsupp.linearCombination (Pol (Option I)) v (row (up l)) =
      Finsupp.linearCombination (Pol I) v (row l) := by
  let _ := Module.compHom D (incl (I := I))
  induction l with
  | nil => simp [up]
  | cons z l ih =>
    obtain ⟨w,j,b⟩ := z
    change Finsupp.linearCombination _ v (row ((w.map some,j,b) :: up l)) = _
    rw [row_cons, row_cons, map_add, map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, ih, ← incl_mono]
    cases b <;> simp only [Bool.cond_true, Bool.cond_false,neg_smul] <;> rfl

private theorem map_up_moves (s : List I) (x y : D) :
    let _ := Module.compHom D (incl (I := I))
    moves (s.map some) x y ↔ moves s x y := by
  let _ := Module.compHom D (incl (I := I))
  have down (w : List (Option I)) (hw : ∀ i ∈ w, i ∈ s.map some) :
      ∃ u : List I, (∀ i ∈ u, i ∈ s) ∧ w = u.map some := by
    induction w with
    | nil => exact ⟨[],by simp⟩
    | cons i w ih =>
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (hw i List.mem_cons_self)
      obtain ⟨u,hu,rfl⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
      exact ⟨j :: u,by simpa [hj] using hu,rfl⟩
  constructor
  · rintro ⟨u,v,hu,hv,e⟩
    obtain ⟨p,hp,rfl⟩ := down u hu
    obtain ⟨q,hq,rfl⟩ := down v hv
    rw [← incl_mono, ← incl_mono] at e
    exact ⟨p,q,hp,hq,e⟩
  · rintro ⟨p,q,hp,hq,e⟩
    refine ⟨p.map some,q.map some,?_,?_,?_⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact List.mem_map_of_mem (hp i hi)
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact List.mem_map_of_mem (hq i hi)
    · rw [← incl_mono, ← incl_mono]
      exact e

private theorem map_up_free (s : List I) (x : D) :
    let _ := Module.compHom D (incl (I := I))
    freeAt (s.map some) x ↔ freeAt s x := by
  let _ := Module.compHom D (incl (I := I))
  induction s with
  | nil => exact Iff.rfl
  | cons i s ih =>
    simp only [List.map_cons, freeAt]
    refine and_congr ih (forall_congr' fun k => not_congr ?_)
    have hm := map_up_moves s ((MvPolynomial.X (some i) ^ (k+1) : Pol (Option I)) • x) x
    dsimp only at hm
    rw [hm]
    have he : (MvPolynomial.X (some i) ^ (k+1) : Pol (Option I)) =
        incl (MvPolynomial.X i ^ (k+1)) := by simp [incl]
    rw [he]
    exact Iff.rfl

variable {D' : Type} [AddCommGroup D'] [Module (Pol I) D']

private theorem maps_moves (F : B →ₗ[Pol I] D') (h : moves s x y) : moves s (F x) (F y) := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  exact ⟨u,v,hu,hv,by rw [← map_smul, ← map_smul,e]⟩

private theorem pulls_free (F : B →ₗ[Pol I] D') (h : freeAt s (F x)) : freeAt s x := by
  induction s with
  | nil => trivial
  | cons i s ih =>
    rw [freeAt] at h ⊢
    refine ⟨ih h.1, fun k hm => h.2 k ?_⟩
    simpa only [map_smul] using maps_moves F hm

/-- The relations over the extended variables: the joined relation and the lifted old ones. -/
def presentation (rs : List (VecCode I J)) (q : Query I J) (r : Scalar I) :=
  joinVar q r :: (q.2.2 ++ rs).map up

private theorem lift_free (rs : List (VecCode I J)) (v : J → B)
    (h : ∀ l ∈ rs, Finsupp.linearCombination (Pol I) v (row l) = 0)
    (l : VecCode I J) (s : List I)
    (hf : freeAt s (Finsupp.linearCombination (Pol I) v (row l))) :
    freeAt s (value ⊥ rs l) := by
  let L := Finsupp.linearCombination (Pol I) v
  have le : relations ⊥ rs ≤ L.ker := by
    rw [relations, sup_bot_eq, Submodule.span_le]
    rintro _ ⟨z,hz,rfl⟩
    exact h z hz
  apply pulls_free ((relations ⊥ rs).liftQ L le)
  exact hf

private theorem values_vanish (rs : List (VecCode I J)) (l : VecCode I J) (h : l ∈ rs) :
    value ⊥ rs l = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [relations, sup_bot_eq]
  exact Submodule.subset_span ⟨l,h,rfl⟩

private theorem specialize (r : Pol I) : ∃ m : Module (Pol (Option I)) B,
    @Module.compHom _ _ B _ _ m _ incl = (inferInstance : Module (Pol I) B) ∧
    ∀ x : B, (MvPolynomial.X (none : Option I) : Pol (Option I)) • x = r • x := by
  let f : Pol (Option I) →+* Pol I := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => Option.elim i r MvPolynomial.X)
  have fe : f.comp incl = RingHom.id (Pol I) := by
    ext i <;> simp [incl,f]
  let m := Module.compHom B f
  refine ⟨m,?_,?_⟩
  · apply Module.ext'
    intro a x
    change (f.comp incl) a • x = a • x
    rw [fe]; rfl
  · intro x
    change f (MvPolynomial.X none) • x = _
    simp [f]

private theorem forward (rs : List (VecCode I J)) (q : Query I J) (r : Scalar I) (s : List I)
    (hf : freeAt s (value ⊥ (q.2.2 ++ rs) q.1))
    (hg : ∀ k : ℕ, ¬ moves s (value ⊥ (q.2.2 ++ rs) q.1)
      (scalar r ^ (k+1) • value ⊥ (q.2.2 ++ rs) q.1)) :
    freeAt (none :: s.map some) (value ⊥ (presentation rs q r) (up q.1)) := by
  let L := q.2.2 ++ rs
  let V := Space ⊥ L
  let v (j : J) : V := (relations ⊥ L).mkQ (Finsupp.single j 1)
  have ev : Finsupp.linearCombination (Pol I) v = (relations ⊥ L).mkQ := by
    ext j; simp [v]; rfl
  obtain ⟨m, em, en⟩ := specialize (B := V) (scalar r)
  have he (l : VecCode I J) : Finsupp.linearCombination (Pol (Option I)) v (row (up l)) =
      value ⊥ L l := by
    have eq := up_eval v l
    dsimp only at eq
    rw [em, ev] at eq
    exact eq
  apply lift_free _ v
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | h
    · rw [joinVar, row_add, row_neg, row_tr, map_add, map_neg, map_smul, he, he,
        show mono [none] = (MvPolynomial.X (none : Option I) : Pol (Option I)) by simp [mono], en]
      simp [value,scalar_eval]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      rw [he]
      exact values_vanish L u hu
  · rw [he,freeAt]
    constructor
    · have e := map_up_free s (value ⊥ L q.1)
      dsimp only at e
      rw [em] at e
      exact e.mpr hf
    · intro k h
      have ep (n : ℕ) (x : V) :
          (MvPolynomial.X (none : Option I) ^ n : Pol (Option I)) • x = scalar r ^ n • x := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ',pow_succ',mul_smul,mul_smul,en,ih]
      rw [ep] at h
      have e := map_up_moves s (value ⊥ L q.1) (scalar r ^ (k+1) • value ⊥ L q.1)
      dsimp only at e
      rw [em] at e
      exact hg k (e.mp (symm h))

/-- Each variable of `s` acts invertibly on `x`. -/
def units (s : List I) (x : B) : Prop :=
  ∀ i ∈ s, ∃ p : Pol I, p • (MvPolynomial.X i : Pol I) • x = x

private theorem lift_old (rs : List (VecCode I J)) (q : Query I J) (r : Scalar I) :
    let D := Space ⊥ (presentation rs q r)
    let _ := Module.compHom D (incl (I := I))
    ∃ F : Space ⊥ (q.2.2 ++ rs) →ₗ[Pol I] D,
      F (value ⊥ (q.2.2 ++ rs) q.1) = value ⊥ (presentation rs q r) (up q.1) ∧
      (MvPolynomial.X none : Pol (Option I)) • value ⊥ (presentation rs q r) (up q.1) =
        scalar r • value ⊥ (presentation rs q r) (up q.1) := by
  let L := presentation rs q r
  let V := Space ⊥ L
  let _ := Module.compHom V (incl (I := I))
  let v (j : J) : V := (relations ⊥ L).mkQ (Finsupp.single j 1)
  let T := Finsupp.linearCombination (Pol I) v
  have ev : Finsupp.linearCombination (Pol (Option I)) v = (relations ⊥ L).mkQ := by
    ext j; simp [v]; rfl
  have he (l : VecCode I J) : T (row l) = value ⊥ L (up l) := by
    have h := up_eval v l
    dsimp only at h
    rw [ev] at h
    exact h.symm
  have le : relations ⊥ (q.2.2 ++ rs) ≤ T.ker := by
    rw [relations,sup_bot_eq,Submodule.span_le]
    rintro _ ⟨l,hl,rfl⟩
    change T (row l) = 0
    rw [he]
    exact values_vanish L _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hl))
  refine ⟨(relations ⊥ (q.2.2 ++ rs)).liftQ T le,he q.1,?_⟩
  have h := values_vanish L (joinVar q r) List.mem_cons_self
  unfold joinVar value at h
  rw [row_add,row_tr,row_neg,map_add,map_smul,map_neg,
    show mono [none] = (MvPolynomial.X (none : Option I) : Pol (Option I)) by simp [mono],
    ← sub_eq_add_neg,sub_eq_zero] at h
  have ht := he (applyScalar r q.1)
  rw [scalar_eval,map_smul,he] at ht
  exact h.trans ht.symm

/-- Suppose each variable in `s` acts invertibly on the given class and the scalar `r`
itself does too. Adjoining a variable acting like `r` makes the enlarged list free with
invertible actions on the lifted class iff `s` was free and no positive power of `r`
returns the class along `s`. -/
theorem extra_iff (rs : List (VecCode I J)) (q : Query I J) (r : Scalar I) (s : List I)
    (hu : units s (value ⊥ (q.2.2 ++ rs) q.1))
    (hr : ∃ p : Pol I, p • scalar r • value ⊥ (q.2.2 ++ rs) q.1 = value ⊥ (q.2.2 ++ rs) q.1) :
    (freeAt (none :: s.map some) (value ⊥ (presentation rs q r) (up q.1)) ∧
      units (none :: s.map some) (value ⊥ (presentation rs q r) (up q.1))) ↔
    (freeAt s (value ⊥ (q.2.2 ++ rs) q.1) ∧
      ∀ k : ℕ, ¬ moves s (value ⊥ (q.2.2 ++ rs) q.1)
        (scalar r ^ (k+1) • value ⊥ (q.2.2 ++ rs) q.1)) := by
  let D := Space ⊥ (presentation rs q r)
  let _ := Module.compHom D (incl (I := I))
  let x := value ⊥ (q.2.2 ++ rs) q.1
  let y := value ⊥ (presentation rs q r) (up q.1)
  obtain ⟨F,hF,hy⟩ := lift_old rs q r
  change F x = y at hF
  change (MvPolynomial.X none : Pol (Option I)) • y = scalar r • y at hy
  have hp (k : ℕ) : (MvPolynomial.X none ^ k : Pol (Option I)) • y = scalar r ^ k • y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_smul,ih,pow_succ,mul_smul]
      change _ = incl (scalar r ^ k) • (scalar r • y)
      change (MvPolynomial.X none : Pol (Option I)) • incl (scalar r ^ k) • y = _
      rw [smul_comm,hy]
  constructor
  · rintro ⟨hf,_⟩
    rw [freeAt] at hf
    have hf' := (map_up_free s y).mp hf.1
    refine ⟨pulls_free F (by rw [hF]; exact hf'),?_⟩
    intro k h
    have hm := maps_moves F h
    rw [map_smul,hF,← hp] at hm
    exact hf.2 k ((map_up_moves s _ _).mpr (symm hm))
  · rintro ⟨hf,hg⟩
    refine ⟨forward rs q r s hf hg, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨p,ep⟩ := hr
      have e := congrArg F ep
      change F (p • scalar r • x) = F x at e
      rw [map_smul,map_smul,hF] at e
      refine ⟨incl p,?_⟩
      change incl p • (MvPolynomial.X none : Pol (Option I)) • y = y
      rw [hy]; exact e
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      obtain ⟨p,ep⟩ := hu j hj
      have e := congrArg F ep
      change F (p • (MvPolynomial.X j : Pol I) • x) = F x at e
      rw [map_smul,map_smul,hF] at e
      refine ⟨incl p,?_⟩
      change incl p • (MvPolynomial.X (some j) : Pol (Option I)) • y = y
      rw [show (MvPolynomial.X (some j) : Pol (Option I)) = incl (MvPolynomial.X j) by simp [incl]]
      exact e

/-- The coded class is free along `s` and every variable of `s` acts on it invertibly. -/
def freeRows (s : List I) (p : VecCode I J × List (VecCode I J)) :=
  let x := value ⊥ p.2 p.1
  freeAt s x ∧ units s x

end ExtraVariable

end OrbitReduction

end

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal
