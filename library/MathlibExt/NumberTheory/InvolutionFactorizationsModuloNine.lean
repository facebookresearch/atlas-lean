/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.GroupTheory.LocallyFinite
import Mathlib.Tactic

namespace MetaMathlibExt
namespace NineInvolutions
public abbrev R := ZMod 9
/-- Four entries a,b,c,d of a matrix acting by (x,y)↦(ax+by,cx+dy). -/
public abbrev M := R×R×R×R
public def det (a : M) := a.1*a.2.2.2-a.2.1*a.2.2.1
public def mm (a b : M) : M := (a.1*b.1+a.2.1*b.2.2.1,a.1*b.2.1+a.2.1*b.2.2.2,
  a.2.2.1*b.1+a.2.2.2*b.2.2.1,a.2.2.1*b.2.1+a.2.2.2*b.2.2.2)
public abbrev good (a : M) := (det a).val%3≠0
public def tr (a : M) := a.1+a.2.2.2
public def adj (a : M) : M := (a.2.2.2,-a.2.1,-a.2.2.1,a.1)
private def unit (k : ℕ) : R := (![1,2,4,5,7,8]:Fin 6→R) (Fin.ofNat 6 k)
private def which (u : R) : ℕ := (![0,0,1,0,2,3,0,4,5]:Fin 9→ℕ) (Fin.ofNat 9 u.val)
public structure G where
  ix : Fin 648
  deriving DecidableEq, Fintype
public def raw (g : G) : M := let n:=g.ix.val; let y:R:=((n/6%9:ℕ):R); let z:=unit n
  if n<486 then let x:R:=((n/54:ℕ):R); (1,x,y,x*y+z)
  else let x:R:=((3*((n-486)/54):ℕ):R); (x,x*y-z,1,y)
private def pivot (m : M) : R := if m.1.val%3≠0 then m.1 else m.2.2.1
public def slot (m : M) : G := let t:=(pivot m)⁻¹; let a:=t • m; let k:=which (det a)
  ⟨Fin.ofNat 648 (if m.1.val%3≠0 then (a.2.1.val*9+a.2.2.1.val)*6+k else
    486+(a.1.val/3*9+a.2.2.2.val)*6+k)⟩
private lemma rawSlot (m : M) (hm : good m) : raw (slot m)=(pivot m)⁻¹ • m ∧
    ((pivot m)⁻¹).val%3≠0 := by
  obtain ⟨a,b,c,d⟩:=m; revert d c b a; decide +kernel
private lemma slotRaw (g : G) : slot (raw g)=g ∧ good (raw g) := (by decide +kernel : ∀ g:G,
    slot (raw g)=g ∧ good (raw g)) g
private lemma goodMult (a b : M) (ha : good a) (hb : good b) : good (mm a b) := by
  have eq : det (mm a b)=det a*det b := by dsimp [det,mm]; ring
  unfold good; rw [eq]
  exact (by decide +kernel : ∀ x y:R,x.val%3≠0 → y.val%3≠0 → (x*y).val%3≠0) _ _ ha hb
private lemma scaled (r : R) (rr : r.val % 3 ≠ 0) (m : M) (h : good m) :
    slot (r • m)=slot m := by
  obtain ⟨a,b,c,d⟩:=m; revert d c b a r; decide +kernel
private lemma normalizeL (a b : M) (ha : good a) (hb : good b) : slot (mm (raw
    (slot a)) b)=slot (mm a b) := by
  have e : mm ((pivot a)⁻¹ • a) b=(pivot a)⁻¹ • (mm a b) := by
    dsimp [mm,Prod.smul_def,smul_eq_mul]; ext <;> ring
  rw [(rawSlot a ha).1,e]; exact scaled _ (rawSlot a ha).2 _ (goodMult _ _ ha hb)
private lemma normalizeR (a b : M) (ha : good a) (hb : good b) : slot (mm a (raw
    (slot b)))=slot (mm a b) := by
  have e : mm a ((pivot b)⁻¹ • b)=(pivot b)⁻¹ • (mm a b) := by
    dsimp [mm,Prod.smul_def,smul_eq_mul]; ext <;> ring
  rw [(rawSlot b hb).1,e]; exact scaled _ (rawSlot b hb).2 _ (goodMult _ _ ha hb)
public def times (a b : G) := slot (mm (raw a) (raw b))
public instance groupG : Group G where
  mul:=times; one:=⟨0⟩; inv:=fun g => slot (adj (raw g))
  mul_assoc:=by
    intro a b c; change times (times a b) c=times a (times b c); unfold times
    rw [normalizeL _ _ (goodMult _ _ (slotRaw a).2 (slotRaw b).2) (slotRaw c).2]
    rw [normalizeR _ _ (slotRaw a).2 (goodMult _ _ (slotRaw b).2 (slotRaw c).2)]
    congr 1; dsimp [mm]; ext <;> ring
  one_mul:=by exact (by decide +kernel : ∀ a:G,times ⟨0⟩ a=a)
  mul_one:=by exact (by decide +kernel : ∀ a:G,times a ⟨0⟩=a)
  inv_mul_cancel:=by exact (by decide +kernel : ∀ a:G,times (slot (adj (raw a))) a=⟨0⟩)
private lemma quotientSpec (a b : M) (ha : good a) (hb : good b) : slot a=slot b ↔ ∃ r:R,
    r.val%3≠0 ∧ r • a=b := by
  constructor
  · intro e
    have h1:= (rawSlot a ha).1; have h2:=(rawSlot b hb).1; rw [e,h2] at h1
    let t:=pivot b*(pivot a)⁻¹
    have pb : (pivot b).val%3≠0 := (by decide +kernel : ∀ p q r s:R,good (p,q,r,s) → (pivot
      (p,q,r,s)).val%3≠0) _ _ _ _ hb
    have iv := (by decide +kernel : ∀ r:R,r.val%3≠0 → r*r⁻¹=1) _ pb
    refine ⟨t,(by decide +kernel : ∀ x y:R,x.val%3≠0 → y.val%3≠0 → (x*y).val%3≠0) _ _ pb
      (rawSlot _ ha).2,?_⟩
    have c:=congrArg ((pivot b) • ·) h1
    rw [smul_smul,smul_smul,iv] at c; simpa using c.symm
  · rintro ⟨r,hr,rfl⟩; exact (scaled r hr _ ha).symm
public def invol : Fin 81→G := fun i => ⟨(![5,11,17,23,29,35,41,47,53,59,64,75,80,91,96,113,
    122,127,142,147,156,167,171,175,185,189,193,203,207,211,221,224,237,240,253,262,275,286,
      289,300,309,320,329,331,339,347,349,357,365,367,375,383,384,399,406,415,422,437,444,451,
      464,471,484,486,487,488,489,490,491,576,577,578,579,580,581,612,613,614,615,616,
      617]:Fin 81→Fin 648) i⟩
public def split (g : G) : Bool := decide ((det (raw g)).val%3=2)
private def involutes (s : G) := s≠1 ∧ s*s=1
private lemma involution_iff (s : G) : Group.IsInvolution s ↔ involutes s := by
  unfold Group.IsInvolution involutes; rw [orderOf_eq_iff (by decide : 0 < 2),pow_two]; constructor
  · exact fun h => ⟨fun e => h.2 1 (by decide) (by decide) (by rw [e,one_pow]),h.1⟩
  · refine fun h => ⟨h.2,fun m hm h0 => ?_⟩
    obtain rfl : m=1 := by omega
    rw [pow_one]; exact h.1
private lemma traces (s : G) : involutes s ↔ tr (raw s)=0 := by
  unfold involutes; revert s; decide +kernel
private lemma traceProd (s g : G) : involutes (s*g) ↔ tr (mm (raw s) (raw g))=0 := by
  rw [traces]; change tr (raw (slot _))=0 ↔ _; let a:=mm (raw s) (raw g)
  have n:=rawSlot a (goodMult _ _ (slotRaw s).2 (slotRaw g).2)
  change tr (raw (slot a))=0 ↔ tr a=0
  rw [n.1,show tr ((pivot a)⁻¹ • a)=(pivot a)⁻¹*tr a by
    dsimp [tr,Prod.smul_def,smul_eq_mul]; ring]
  exact (by decide +kernel : ∀ r t:R,r.val%3≠0 → (r*t=0 ↔ t=0)) _ _ n.2
public abbrev reflect (g : G) (i : Fin 81) := tr (mm (raw (invol i)) (raw g))=0
public def tally (g : G) := (Finset.univ.filter (fun i => decide (reflect g i))).card
public def splitTally (g : G) := (Finset.univ.filter (fun i => decide (reflect g i) && split
    (invol i))).card
private lemma ij : Function.Injective invol := (by decide +kernel : ∀ i j,invol i=invol j → i=j)
private lemma roster (s : G) : involutes s ↔ ∃! i,invol i=s := by
  rw [traces]; constructor
  · intro h; obtain ⟨i,e⟩:=(by decide +kernel : ∀ s:G,tr (raw s)=0 → ∃ i,invol i=s) s h
    exact ⟨i,e,fun j f => ij (f.trans e.symm)⟩
  · rintro ⟨i,rfl,_⟩; exact (by decide +kernel : ∀ i,tr (raw (invol i))=0) i
private lemma pair (g s t : G) : involutes s ∧ involutes t ∧ s*t=g ↔ ∃! j : Fin 81,invol j=s ∧
    reflect g j ∧ t=s*g := by
  constructor
  · rintro ⟨hs,ht,rfl⟩; obtain ⟨i,hi,only⟩:=(roster s).mp hs
    have e : s*(s*t)=t := by rw [←mul_assoc,hs.2,one_mul]
    refine ⟨i,⟨hi,?_,e.symm⟩,fun j hj => only _ hj.1⟩
    change tr (mm (raw (invol i)) _)=0; rw [hi,←traceProd,e]; exact ht
  · rintro ⟨j,⟨eq,hr,rfl⟩,_⟩; have hs:involutes s := by
      rw [←eq,traces]; exact (by decide +kernel : ∀ j,tr (raw (invol j))=0) j
    refine ⟨hs,?_,?_⟩
    · apply (traceProd ..).mpr; simpa only [reflect,eq] using hr
    · rw [←mul_assoc,hs.2,one_mul]
public def types : Fin 12 → ℕ×ℕ×ℕ := ![(1, 81, 54),(2, 6, 3),(2, 12, 6),(3, 9, 9),(3, 18, 9),
    (3, 27, 27),(3, 36, 18),(4, 12, 6),(6, 6, 3),(6, 12, 6),(9, 9, 9),(12, 12, 6)]
public def freq : Fin 12→ℕ := ![1,54,27,72,12,8,6,54,108,54,144,108]
private def representative : Fin 14→G := fun j => ⟨(![0,1,2,5,6,18,60,61,64,66,68,69,71,
    182]:Fin 14→Fin 648) j⟩
private def kind : Fin 14→Fin 12 := ![0,8,4,1,10,5,9,11,2,10,3,7,11,6]
private def witnessData : Fin 24→Fin 27→Fin 648 := ![
  ![647,5,365,491,635,491,48,53,210,537,372,535,49,47,213,538,377,534,376,41,377,527,646,527,
    50,35,212],
  ![539,374,537,51,29,215,534,373,536,377,23,371,526,647,526,52,17,214,535,376,539,53,11,211,
    536,375,538],
  ![599,437,633,458,613,478,639,643,598,609,621,629,636,600,618,596,626,632,609,474,643,471,
    629,469,632,639,641],
  ![605,605,619,646,612,602,640,638,630,611,456,645,453,625,442,634,601,619,621,612,641,604,
    616,606,598,622,620],
  ![598,434,630,445,614,485,621,637,603,635,607,617,597,622,618,638,636,600,610,470,642,472,
    626,467,641,597,645],
  ![633,605,605,620,624,613,646,633,608,606,483,644,463,628,450,629,595,637,621,619,613,640,
    636,604,604,635,620],
  ![635,329,473,545,485,545,470,593,484,591,478,341,477,590,473,335,485,588,479,365,641,581,
    635,581,472,589,480],
  ![593,474,377,479,592,469,371,481,590,647,347,647,580,641,580,468,591,482,589,476,359,475,
    588,471,353,483,592],
  ![597,433,631,438,617,458,634,637,639,603,603,623,600,612,608,594,618,622,607,460,647,474,
    627,471,630,605,623],
  ![619,614,639,638,602,620,598,628,634,609,451,643,455,629,476,637,647,594,607,619,627,642,
    614,604,636,640,632],
  ![596,436,634,485,612,465,625,597,639,623,621,615,618,628,615,644,635,606,608,481,646,468,
    624,447,623,639,605],
  ![631,609,613,638,640,602,602,631,618,610,463,642,450,626,452,637,599,647,635,601,601,599,
    620,622,636,640,604],
  ![634,328,472,599,478,599,484,647,470,358,476,643,473,644,477,646,483,352,646,364,646,635,
    640,635,480,643,472],
  ![340,478,645,469,646,479,642,485,334,484,346,640,634,634,634,482,645,468,376,474,647,471,
    642,475,644,481,370],
  ![595,435,635,478,615,438,632,603,621,623,616,637,644,616,600,638,636,634,611,440,645,469,
    625,473,641,645,596],
  ![611,623,625,602,614,610,596,620,618,607,476,647,451,627,456,630,641,637,601,601,621,640,
    604,622,594,624,630],
  ![594,432,632,465,616,445,639,595,643,631,603,603,636,638,600,600,633,622,606,468,644,470,
    628,481,627,599,641],
  ![619,623,617,595,618,620,640,638,602,608,449,646,483,624,454,619,641,601,633,611,615,622,
    626,617,642,631,610],
  ![626,477,624,462,628,484,631,611,595,629,623,595,638,606,594,634,612,642,642,459,646,443,
    644,475,599,599,621],
  ![609,635,627,616,632,636,646,598,610,629,464,625,480,627,448,619,625,633,597,597,607,596,
    644,614,608,640,630],
  ![624,441,628,479,626,457,613,633,641,643,595,607,594,594,620,608,630,626,647,446,643,462,
    645,484,639,611,599],
  ![631,617,647,634,606,598,624,618,598,627,482,629,444,625,475,597,645,615,609,637,635,622,
    628,632,596,596,610],
  ![611,482,607,444,609,466,605,645,613,617,631,627,612,628,630,646,602,614,645,464,647,480,
    646,457,617,625,635],
  ![643,603,615,600,644,616,612,634,626,606,477,610,461,608,439,633,613,601,629,615,647,632,
    616,604,624,614,642]]
private def witness (g : G) := witnessData (Fin.ofNat 24 (g.ix.val/27)) (Fin.ofNat 27 g.ix.val)
private def familyData : Fin 24→Fin 27→Fin 14 := ![
  ![0,1,2,1,2,3,4,1,4,1,4,3,4,1,4,1,4,3,5,1,2,1,2,3,4,1,4],
  ![1,4,3,4,1,4,1,4,3,5,1,2,1,2,3,4,1,4,1,4,3,4,1,4,1,4,3],
  ![4,1,4,1,4,3,6,7,6,7,8,7,9,7,10,11,4,12,9,1,9,3,9,1,6,11,8],
  ![11,6,11,4,12,9,7,10,11,10,3,10,1,10,1,8,12,6,12,6,12,10,11,4,12,9,7],
  ![4,1,4,1,4,3,9,7,10,11,4,12,6,11,8,11,6,11,10,3,10,1,10,1,10,11,4],
  ![12,9,7,6,7,6,7,8,7,9,1,9,3,9,1,4,12,9,7,10,11,8,12,6,12,6,12],
  ![5,1,2,1,2,3,9,1,9,3,9,1,10,3,10,1,10,1,2,1,13,1,13,3,9,1,9],
  ![3,9,1,10,3,10,1,10,1,13,1,5,1,5,3,9,1,9,3,9,1,10,3,10,1,10,1],
  ![4,1,4,1,4,3,6,11,8,11,6,11,10,11,4,12,9,7,9,1,9,3,9,1,8,12,6],
  ![12,6,12,9,7,10,11,4,12,10,3,10,1,10,1,6,7,6,7,8,7,4,12,9,7,10,11],
  ![4,1,4,1,4,3,4,12,9,7,10,11,6,7,6,7,8,7,10,3,10,1,10,1,9,7,10],
  ![11,4,12,8,12,6,12,6,12,9,1,9,3,9,1,10,11,4,12,9,7,6,11,8,11,6,11],
  ![5,1,2,1,2,3,10,3,10,1,10,1,9,1,9,3,9,1,13,1,5,1,5,3,10,3,10],
  ![1,10,1,9,1,9,3,9,1,2,1,13,1,13,3,10,3,10,1,10,1,9,1,9,3,9,1],
  ![4,1,4,1,4,3,8,12,6,12,6,12,4,12,9,7,10,11,9,1,9,3,9,1,6,7,6],
  ![7,8,7,10,11,4,12,9,7,10,3,10,1,10,1,6,11,8,11,6,11,9,7,10,11,4,12],
  ![4,1,4,1,4,3,10,11,4,12,9,7,8,12,6,12,6,12,10,3,10,1,10,1,4,12,9],
  ![7,10,11,6,11,8,11,6,11,9,1,9,3,9,1,9,7,10,11,4,12,6,7,6,7,8,7],
  ![8,3,8,3,8,3,10,12,9,11,4,7,4,11,10,7,9,12,6,1,6,1,6,1,9,7,4],
  ![12,10,11,9,7,4,12,10,11,6,1,6,1,6,1,4,11,10,7,9,12,10,12,9,11,4,7],
  ![6,1,6,1,6,1,9,7,4,12,10,11,9,7,4,12,10,11,6,1,6,1,6,1,4,11,10],
  ![7,9,12,10,12,9,11,4,7,8,3,8,3,8,3,10,12,9,11,4,7,4,11,10,7,9,12],
  ![6,1,6,1,6,1,4,11,10,7,9,12,10,12,9,11,4,7,8,3,8,3,8,3,10,12,9],
  ![11,4,7,4,11,10,7,9,12,6,1,6,1,6,1,9,7,4,12,10,11,9,7,4,12,10,11]]
private def family (g : G) := familyData (Fin.ofNat 24 (g.ix.val/27)) (Fin.ofNat 27 g.ix.val)
public def tag (g : G) := kind (family g)
private lemma orbit (g : G) : g=⟨witness g⟩*representative (family g)*(⟨witness g⟩:G)⁻¹ :=
    (by decide +kernel : ∀ g:G,g=⟨witness g⟩*representative (family g)*(⟨witness g⟩:G)⁻¹) g
private lemma invariant (q s : G) : involutes (q*s*q⁻¹) ↔ involutes s := by
  let f:=MulAut.conj q
  change (f s≠1 ∧ f s*f s=1) ↔ (s≠1 ∧ s*s=1); rw [←map_mul]
  have test (x:G) : f x=1 ↔ x=1 := by
    simpa only [map_one] using (show f x=f 1 ↔ x=1 from f.injective.eq_iff)
  exact and_congr (not_congr (test s)) (test _)
private lemma splitConj (q s : G) : split (q*s*q⁻¹)=split s := by
  let chi (g:G) := (det (raw g)).val%3
  have h (a b:G) : chi (a*b)=(chi a*chi b)%3 := by
    let m:=mm (raw a) (raw b); have n:=rawSlot m (goodMult _ _ (slotRaw a).2 (slotRaw b).2)
    change (det (raw (slot m))).val%3=_; rw [n.1]
    have e : det ((pivot m)⁻¹ • m)=(pivot m)⁻¹^2*det (raw a)*det (raw b) := by
      dsimp [m,det,Prod.smul_def,smul_eq_mul,mm]; ring
    rw [e]; exact (by decide +kernel : ∀ u x y:R,u.val%3≠0 →
      (u^2*x*y).val%3=(x.val%3*(y.val%3))%3) _ _ _ n.2
  have z := h q q⁻¹; rw [mul_inv_cancel] at z
  have b : chi 1=1 := by decide +kernel
  rw [b] at z
  have e : chi (q*s*q⁻¹)=chi s := by
    rw [h,h]; have rr : ∀ x:G,chi x<3 := fun g => Nat.mod_lt _ (by decide)
    exact (by decide +kernel : ∀ a b c:Fin 3,1=a.val*c.val%3 → (a.val*b.val%3)*c.val%3=b.val)
      ⟨_,rr q⟩ ⟨_,rr s⟩ ⟨_,rr q⁻¹⟩ z
  exact congrArg (fun n:ℕ => decide (n=2)) e
private lemma conjugation (g q : G) : tally (q*g*q⁻¹)=tally g ∧ splitTally
    (q*g*q⁻¹)=splitTally g := by
  classical
  have valid (i : Fin 81) : involutes (invol i) := (traces _).mpr ((by decide +kernel : ∀ i,
    tr (raw (invol i))=0) i)
  let ix (q:G) (i:Fin 81) := Classical.choose (((roster _).mp ((invariant q _).mpr
    (valid i))).exists)
  have spec (q:G) (i:Fin 81) : invol (ix q i)=q*invol i*q⁻¹ := Classical.choose_spec
    (((roster _).mp ((invariant q _).mpr (valid i))).exists)
  have inj : Function.Injective invol := (by decide +kernel : ∀ i j,invol i=invol j → i=j)
  let eqv : Fin 81 ≃ Fin 81 := {
    toFun:=ix q
    invFun:=ix q⁻¹
    left_inv:=fun i => inj (by rw [spec,spec]; group)
    right_inv:=fun i => inj (by rw [spec,spec]; group) }
  have law (i:Fin 81) : reflect (q*g*q⁻¹) (eqv i) ↔ reflect g i := by
    change tr (mm (raw (invol (ix q i))) _)=0 ↔ tr (mm _ _)=0; rw [←traceProd,←traceProd,spec]
    rw [show q*invol i*q⁻¹*(q*g*q⁻¹)=q*(invol i*g)*q⁻¹ by group,invariant]
  have sp (i:Fin 81) : split (invol (eqv i))=split (invol i) := by
    change split (invol (ix q i))=_; rw [spec,splitConj]
  constructor
  · unfold tally; apply Finset.card_equiv eqv.symm; intro i; have t:=law (eqv.symm i); simpa using t
  · unfold splitTally; apply Finset.card_equiv eqv.symm; intro i; have t:=law (eqv.symm i)
    have u:=sp (eqv.symm i); simp_all
private lemma orderRep (j : Fin 14) : orderOf (representative j)=(types (kind j)).1 := by
  apply (orderOf_eq_iff ((by decide +kernel : ∀ j:Fin 14,0<(types (kind j)).1) j)).mpr
  refine ⟨(by decide +kernel : ∀ j:Fin 14,(representative j)^(types (kind j)).1=1) j,?_⟩
  intro n hn hp; have lim:=(by decide +kernel : ∀ j:Fin 14,(types (kind j)).1≤12) j
  exact (by decide +kernel : ∀ (j:Fin 14) (n:Fin 12),n.val<(types (kind j)).1 → 0 < n.val →
    (representative j)^n.val≠1) j ⟨n,by omega⟩ hn hp
public def lines : Fin 4→ZMod 3×ZMod 3 := ![(1,0),(1,1),(1,2),(0,1)]
public abbrev fixes (g : G) (i : Fin 4) := let v := lines i; let m := raw g
  let a : ZMod 3 := m.1.val; let b : ZMod 3 := m.2.1.val
  let c : ZMod 3 := m.2.2.1.val; let d : ZMod 3 := m.2.2.2.val
  (a*v.1+b*v.2)*v.2=(c*v.1+d*v.2)*v.1
private lemma splitLines (g : G) (h : involutes g) : (Finset.univ.filter (fixes g)).card=if split
    g then 2 else 0 := by
  obtain ⟨j,rfl,_⟩:=(roster _).mp h
  exact (by decide +kernel : ∀ i:Fin 81,
    (Finset.univ.filter (fixes (invol i))).card=if split (invol i) then 2 else 0) j
private lemma profile (g : G) : (orderOf g,tally g,splitTally g)=types (tag g) := by
  let q:G:=⟨witness g⟩; let j:=family g
  have e : g=q*representative j*q⁻¹ := orbit g; change _=types (kind j); conv_lhs => rw [e]
  have ord : orderOf (q*representative j*q⁻¹)=orderOf (representative j) := orderOf_injective
    (MulAut.conj q).toMonoidHom (MulAut.conj q).injective _
  rw [ord,orderRep,(conjugation (representative j) q).1,(conjugation (representative j) q).2]
  exact (by decide +kernel : ∀ j:Fin 14,((types (kind j)).1,tally (representative j),
    splitTally (representative j))=types (kind j)) j
end NineInvolutions
open NineInvolutions

/-- **Involution factorizations in the projective linear group modulo nine.**
Let I be the elements of exact order two in G=PGL₂(ℤ/9). An involution is split if its
reduction fixes two lines over 𝔽₃, equivalently its determinant is 2 modulo 3. Of the
648 elements, 81 are involutions: 54 split and 27 nonsplit. For each g write (d,a) for its
number of ordered factorizations g=st in I and the number with split s. At order one the
pair is (81,54). At order two, (6,3) occurs 54 times and (12,6) occurs 27 times. At order
three, (9,9),(18,9),(27,27),(36,18) occur 72,12,8,6 times. At order four (12,6) occurs
54 times. At order six (6,3) and (12,6) occur 108 and 54 times. At orders nine and twelve
the respective pairs are (9,9) and (12,6), occurring 144 and 108 times. There are no other
orders. In particular every element is a product of two involutions.

Source: Ralph Greenberg, *Introduction to Iwasawa Theory for Elliptic Curves*,
[posed as an exercise in 1.11, p. 15](https://sites.math.washington.edu/~greenber/Park.ps#page=19). -/
public theorem involution_factorizations_in_the_projective_linear_group_modulo_nine :
    (∀ a b : M,good a → good b → (slot a=slot b ↔ ∃ r:R,r.val%3≠0 ∧ r • a=b)) ∧
    (∀ g:G,slot (raw g)=g ∧ good (raw g)) ∧ Fintype.card G=648 ∧
    (∀ g s t:G,Group.IsInvolution s ∧ Group.IsInvolution t ∧ s*t=g ↔
      ∃! j,invol j=s ∧ reflect g j ∧ t=s*g) ∧
    (∀ g:G,Group.IsInvolution g → (Finset.univ.filter (fixes g)).card=if split g then 2 else 0) ∧
    (Finset.univ.filter fun i => split (invol i)).card=54 ∧
    (∀ g:G,(orderOf g,tally g,splitTally g)=types (tag g)) ∧
    (∀ k:Fin 12,(Finset.univ.filter (fun g:G => tag g=k)).card=freq k) :=
  ⟨quotientSpec,slotRaw,by decide +kernel,fun g s t => by
    rw [involution_iff,involution_iff]; exact pair g s t,
    fun g h => splitLines g ((involution_iff g).mp h),by decide +kernel,profile,by decide +kernel⟩
end MetaMathlibExt
