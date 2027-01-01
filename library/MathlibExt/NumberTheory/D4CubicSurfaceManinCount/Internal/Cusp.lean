/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal.Grid
import MathlibExt.NumberTheory.DirichletPolynomial.DivisorMoments

@[expose] public section

namespace MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal

namespace Descent
open Filter
variable {B : ℝ} {p : Frame} {t : Triple}
variable {s : Spine}
variable {a j k x y : ℤ} {v w z : Pair}
open Finset
namespace Cusp

open Grid

noncomputable def side (q b : ℤ) (L : ℝ) := 2 * L * q / b

noncomputable def err (p : Frame) (H T : ℝ) :=
  ((offAxis p.a p.b p.c (side p.q p.b (8*H) / T) (side p.q p.c (8*H) / T)).card:ℝ)

private lemma side_bound {q b : ℤ} {L : ℝ} (hb : 0 < b) (hn : x ≠ 0)
    (hx : |((b * x : ℤ) : ℝ)| ≤ L * q) :
    (b:ℝ) ≤ L*q ∧ 1 ≤ side q b L ∧ x ∈ band (-(side q b L)/2) (side q b L) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [Int.cast_mul,abs_mul,abs_of_pos hb'] at hx
  have hn' : (1:ℝ) ≤ |(x:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |x| from abs_pos.mpr hn)
  have he := (le_mul_of_one_le_right hb'.le hn').trans hx
  have he' : |(x:ℝ)| ≤ side q b L / 2 := by
    unfold side; field_simp; linarith
  have hu := hn'.trans he'
  rw [abs_le] at he'
  exact ⟨he,by linarith,mem_band.mpr (by constructor <;> linarith)⟩

lemma side_vol {q a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hq : q ^ 2 = d * (a * b * c)) (L S : ℝ) :
    side q b L * side q c S / a = 4 * d * L * S := by
  have e : (q:ℝ)^2 = d*(a*b*c:ℝ) := by exact_mod_cast hq
  unfold side
  field_simp
  linear_combination 4*L*S*e

private lemma in_slice {q a b c x y z : ℤ} (he : a * x + b * y + c * z = q)
    {X Y : ℝ} (hy : y ∈ band (-X / 2) X) (hz : z ∈ band (-Y / 2) Y) :
    (y,z) ∈ slice a b c q (rect (-X/2) (-Y/2) X Y) := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,⟨-x,?_⟩⟩
  dsimp [lin]; linear_combination he

private lemma side_mono {q b : ℤ} {L S : ℝ} (hq : 0 < q) (hb : 0 < b) (h : L ≤ S) :
    side q b L ≤ side q b S := by unfold side; gcongr

private lemma regular {q a b c d : ℤ} {T L S H : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hq : 0 < q) (hd : 0 < d) (hab : IsRelPrime a b) (hac : IsRelPrime a c)
    (he : q ^ 2 = d * (a * b * c)) (hT : 1 ≤ T) (hl : 0 ≤ L) (hs : 0 ≤ S) (hL : L ≤ 8 * H) (hS : S ≤
        8 * H)
    (D : Finset Pair) (hD : ∀ v ∈ D, v.1 ≠ 0 ∧ v.2 ≠ 0 ∧
      |((b * v.1 : ℤ) : ℝ)| ≤ L * q ∧ |((c * v.2 : ℤ) : ℝ)| ≤ S * q ∧ sol a b c q v) :
    (D.card:ℝ) ≤ 176*d*L*S + 4*T*(1+(offAxis a b c
      (side q b (8*H)/T) (side q c (8*H)/T)).card) := by
  have ht := zero_lt_one.trans_le hT
  by_cases hn : D.Nonempty
  · obtain ⟨v,hv⟩ := hn
    obtain ⟨hn,hk,hx,hy,_⟩ := hD v hv
    have hX := (side_bound hb hn hx).2.1
    have hY := (side_bound hc hk hy).2.1
    let X := side q b L
    let Y := side q c S
    have hs : D ⊆ slice a b c q (rect (-X/2) (-Y/2) X Y) := by
      intro w hw
      obtain ⟨hm,hn,hx,hy,he⟩ := hD w hw
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(side_bound hb hm hx).2.2,(side_bound hc hn
          hy).2.2⟩,he⟩
    apply le_trans (Nat.cast_le.mpr (card_le_card hs))
    apply (upper_box ha hab hac hX hY hT q).trans
    apply add_le_add
    · rw [mul_assoc, mul_div_assoc,side_vol ha hb hc he]; exact le_of_eq (by ring)
    · have h1 := side_mono hq hb hL
      have h2 := side_mono hq hc hS
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add le_rfl (Nat.cast_le.mpr (offAxis_mono
        (div_le_div_of_nonneg_right h1 ht.le) (div_le_div_of_nonneg_right h2 ht.le)))
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]; positivity

structure Region (p : Frame) (A B C : ℝ) (v : Pair) : Prop where
  lin : p.a*(liftPair p v).u + p.b*v.1 + p.c*v.2 = p.q
  nz : (liftPair p v).u ≠ 0 ∧ v.1 ≠ 0 ∧ v.2 ≠ 0
  x : |((p.a*(liftPair p v).u:ℤ):ℝ)| ≤ A*p.q
  y : |((p.b*v.1:ℤ):ℝ)| ≤ B*p.q
  z : |((p.c*v.2:ℤ):ℝ)| ≤ C*p.q

variable {L S H T : ℝ}

private lemma pivot (hp : Valid p) (hT : 1 ≤ T) (hs : 0 ≤ S) (hl : S ≤ L) (hL : L ≤ 4 * H)
    (D : Finset Pair) (hD : ∀ v ∈ D, Region p S L L v) :
    (D.card:ℝ) ≤ 208*p.d*L*S + 4*T*(1+err p H T) := by
  have ha := hp.ha
  have hb := hp.hb
  have hc := hp.hc
  have hd := hp.hd
  have hq := hp.hq
  have ht := zero_lt_one.trans_le hT
  have h0 := hs.trans hl
  by_cases hn : D.Nonempty
  · obtain ⟨v,hv⟩ := hn
    have h := hD v hv
    have hX := (side_bound hb h.nz.2.1 h.y).2.1
    have hY := (side_bound ha h.nz.1 h.x).2.1
    have hZ := (side_bound hc h.nz.2.2 h.z).1
    let X := side p.q p.b L
    let Y := side p.q p.a S
    let Z := side p.q p.c (8*H)
    have hsub : D.card ≤ (slice p.c p.b p.a p.q (rect (-X/2) (-Y/2) X Y)).card := by
      apply card_le_card_of_injOn (fun v => (v.1,(liftPair p v).u))
      · intro w hw
        have hw' := hD w hw
        apply in_slice (x := w.2) _ (side_bound hb hw'.nz.2.1 hw'.y).2.2
          (side_bound ha hw'.nz.1 hw'.x).2.2
        linarith [hw'.lin]
      · intro u hu w hw e
        obtain ⟨e1,e2⟩ := Prod.mk.inj e
        have eq := (hD u hu).lin
        rw [e1,e2] at eq
        exact Prod.ext e1 (mul_left_cancel₀ hc.ne'
            (by linarith [(hD w hw).lin] : p.c*u.2 = p.c*w.2))
    have h₁ : (p.c:ℝ) ≤ p.b*X := by
      apply hZ.trans; unfold X side; field_simp; nlinarith
    have h₂ : (p.b:ℝ)*X + p.a*Y ≤ (p.c:ℝ)*Z := by
      unfold X Y Z side
      rw [mul_div_cancel₀ _ (by positivity : (p.b:ℝ) ≠ 0),
        mul_div_cancel₀ _ (by positivity : (p.a:ℝ) ≠ 0),
        mul_div_cancel₀ _ (by positivity : (p.c:ℝ) ≠ 0)]
      nlinarith [mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ p.q by positivity),
        mul_le_mul_of_nonneg_right hL (show (0:ℝ) ≤ p.q by positivity)]
    apply le_trans (Nat.cast_le.mpr hsub)
    apply (upper_rotate hc hb ha hp.bc.symm hp.ac.symm hp.ab.symm hX hY hT p.q h₁ h₂).trans
    apply add_le_add
    · have eq : p.q^2 = p.d*(p.c*p.b*p.a) := by rw [hp.key]; ring
      rw [mul_assoc,mul_div_assoc,side_vol hc hb ha eq]; exact le_of_eq (by ring)
    · have hm := side_mono hq hb (show L ≤ 8*H by linarith)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Nat.cast_le.mpr
        (offAxis_mono (div_le_div_of_nonneg_right hm ht.le) le_rfl))) (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]; unfold err; positivity

private lemma other (hp : Valid p) (hT : 1 ≤ T) (hs : 0 ≤ S) (hl : S ≤ L) (hL : L ≤ 4 * H)
    (D : Finset Pair) (hD : (∀ v ∈ D, Region p L L S v) ∨ (∀ v ∈ D, Region p L S L v)) :
    (D.card:ℝ) ≤ 208*p.d*L*S + 4*T*(1+err p H T) := by
  have hd := hp.hd
  have ht := zero_lt_one.trans_le hT
  have h0 := hs.trans hl
  have hle : 176*p.d*L*S ≤ 208*p.d*L*S := by
    gcongr; norm_num
  rcases hD with h|h
  · refine le_trans ?_ (add_le_add hle le_rfl)
    apply regular hp.ha hp.hb hp.hc hp.hq hd hp.ab hp.ac hp.key hT h0 hs
      (by linarith) (by linarith)
    intro v hv
    have hh := h v hv
    exact ⟨hh.nz.2.1,hh.nz.2.2,hh.y,hh.z,⟨-(liftPair p
        v).u,by dsimp [lin]; linear_combination hh.lin⟩⟩
  · let E := D.image Prod.swap
    have he : E.card = D.card := card_image_of_injective _ Prod.swap_injective
    rw [← he]
    have hkey : p.q^2 = p.d*(p.a*p.c*p.b) := by rw [hp.key]; ring
    apply le_trans (regular hp.ha hp.hc hp.hb hp.hq hd hp.ac hp.ab hkey hT h0 hs
      (H := H) (by linarith) (by linarith) E ?_)
    · exact add_le_add hle (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Nat.cast_le.mpr offAxis_swap)) (by positivity))
    · intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      have hh := h w hw
      exact ⟨hh.nz.2.2,hh.nz.2.1,hh.z,hh.y,⟨-(liftPair p
          w).u,by dsimp [lin]; linear_combination hh.lin⟩⟩

def zone (p : Frame) (L S : ℝ) (v : Pair) :=
  Region p S L L v ∨ Region p L L S v ∨ Region p L S L v

open Classical in
private lemma union3 {α : Type*} (A : Finset α) (P Q R : α → Prop)
    (h : ∀ x ∈ A, P x ∨ Q x ∨ R x) (l m n : ℝ)
    (hP : ∀ D : Finset α, (∀ x ∈ D, P x) → (D.card:ℝ) ≤ l)
    (hQ : ∀ D : Finset α, (∀ x ∈ D, Q x) → (D.card:ℝ) ≤ m)
    (hR : ∀ D : Finset α, (∀ x ∈ D, R x) → (D.card:ℝ) ≤ n) :
    (A.card:ℝ) ≤ l + m + n := by
  let U := A.filter P
  let V := A.filter Q
  let W := A.filter R
  have hsub : A ⊆ U ∪ V ∪ W := by
    intro x hx
    rcases h x hx with e|e|e <;> simp [U,V,W,hx,e]
  have hle : A.card ≤ U.card+V.card+W.card := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  exact le_trans (by exact_mod_cast hle : (A.card:ℝ) ≤ U.card+(V.card:ℝ)+W.card)
    (add_le_add (add_le_add (hP _ fun _ hx => (mem_filter.mp hx).2)
      (hQ _ fun _ hx => (mem_filter.mp hx).2)) (hR _ fun _ hx => (mem_filter.mp hx).2))

private lemma zone_card (hp : Valid p) (hT : 1 ≤ T) (hs : 0 ≤ S) (hl : S ≤ L) (hL : L ≤ 4 * H)
    (D : Finset Pair) (hD : ∀ v ∈ D, zone p L S v) :
    (D.card:ℝ) ≤ 624*p.d*L*S + 12*T*(1+err p H T) := by
  apply le_trans (union3 D (Region p S L L) (Region p L L S) (Region p L S L) hD _ _ _
    (pivot hp hT hs hl hL) (fun A h => other hp hT hs hl hL A (Or.inl h))
    (fun A h => other hp hT hs hl hL A (Or.inr h)))
  exact le_of_eq (by ring)

def box (L S x y z : ℝ) := |x| ≤ L ∧ |y| ≤ L ∧ |z| ≤ L ∧ (|x| ≤ S ∨ |y| ≤ S ∨ |z| ≤ S)

private lemma tiny {R S x y z : ℝ} (hr : 1 ≤ R) (hs : 0 < S) (h : x + y + z = 1)
    (hprod : |x| * |y| * |z| ≤ R ^ 2 * S) (hx : 4 * R < |x|) : |x| ≤ S ∨ |y| ≤ S ∨ |z| ≤ S := by
  have h' : |x| ≤ 1+|y|+|z| := by
    calc |x| = |1 + -y + -z| := by congr 1; linarith
         _ ≤ |1 + -y| + |-z| := abs_add_le _ _
         _ ≤ |(1:ℝ)| + |-y| + |-z| := add_le_add (abs_add_le _ _) le_rfl
         _ = _ := by simp
  have h0 : 0 < R := by linarith
  have hh : R < |x| := by linarith
  by_contra! hn
  rcases (show R < |y| ∨ R < |z| by by_contra! hf; linarith) with hy|hz
  · apply hprod.not_gt
    rw [sq]; gcongr; exact hn.2.2
  · apply hprod.not_gt
    rw [sq,mul_right_comm R R]; gcongr; exact hn.2.1

private lemma tiny_any {R S x y z : ℝ} (hr : 1 ≤ R) (hs : 0 < S) (h : x + y + z = 1)
    (hprod : |x| * |y| * |z| ≤ R ^ 2 * S) (hx : ¬(|x| ≤ 4*R ∧ |y| ≤ 4*R ∧ |z| ≤ 4*R)) :
    |x| ≤ S ∨ |y| ≤ S ∨ |z| ≤ S := by
  by_cases h1 : |x| ≤ 4*R
  · by_cases h2 : |y| ≤ 4*R
    · have h3 := lt_of_not_ge (fun e => hx ⟨h1,h2,e⟩)
      have ht := tiny (x := z) (y := x) (z := y) hr hs (by linarith)
        (by rw [mul_assoc,mul_comm |z|]; exact hprod) h3
      tauto
    · have ht := tiny (x := y) (y := x) (z := z) hr hs (by linarith)
        (by rw [mul_comm |y|]; exact hprod) (lt_of_not_ge h2)
      tauto
  · exact tiny hr hs h hprod (lt_of_not_ge h1)

private lemma boxes {x y z h : ℝ} (hh : 1 ≤ h) (hl : x + y + z = 1)
    (hx : |x| ≤ h ^ 5) (hy : |y| ≤ h ^ 5) (hz : |z| ≤ h ^ 5) (hp : |x * y * z| ≤ h ^ 5) :
    box (4*h^2) (h^2) x y z ∨ box (4*h^3) h x y z ∨ box (4*h^5) h⁻¹ x y z := by
  rw [abs_mul,abs_mul] at hp
  have h0 := zero_lt_one.trans_le hh
  by_cases hc : |x| ≤ 4*h^2 ∧ |y| ≤ 4*h^2 ∧ |z| ≤ 4*h^2
  · have hsmall : |x| ≤ h^2 ∨ |y| ≤ h^2 ∨ |z| ≤ h^2 := by
      by_contra! hhg
      apply hp.not_gt
      calc
        _ ≤ (h:ℝ)^6 := pow_le_pow_right₀ hh (by decide)
        _ = (h:ℝ)^2 * h^2 * h^2 := by ring
        _ < _ := by gcongr <;> tauto
    exact Or.inl ⟨hc.1,hc.2.1,hc.2.2,hsmall⟩
  right
  by_cases hm : |x| ≤ 4*h^3 ∧ |y| ≤ 4*h^3 ∧ |z| ≤ 4*h^3
  · exact Or.inl ⟨hm.1,hm.2.1,hm.2.2,tiny_any (one_le_pow₀ hh) h0 hl
      (hp.trans_eq (by ring)) hc⟩
  · have hb : h^5 ≤ 4*h^5 := by linarith [pow_pos h0 5]
    exact Or.inr ⟨hx.trans hb,hy.trans hb,hz.trans hb,tiny_any (one_le_pow₀ hh)
      (inv_pos.mpr h0) hl (hp.trans_eq (by field_simp)) hm⟩

open Classical in
private lemma patch_boxes {h : ℝ} (hp : Valid p) (hh : 1 ≤ h) (hB : B ≤ (p.d : ℝ) * p.q * h ^ 5)
    (hv : v ∈ patch B p) :
    zone p (4*h^2) (h^2) v ∨ zone p (4*h^3) h v ∨ zone p (4*h^5) h⁻¹ v := by
  let t := liftPair p v
  have f : Fiber B p t := (mem_filter.mp hv).2
  have hq : (0:ℝ) < p.q := by exact_mod_cast hp.hq
  have hd : (0:ℝ) < p.d := by exact_mod_cast hp.hd
  let x : ℤ := p.a*t.u
  let y : ℤ := p.b*v.1
  let z : ℤ := p.c*v.2
  have aux {i : ℤ} (h0 : |((p.d*i:ℤ):ℝ)| ≤ B) : |(i:ℝ)/p.q| ≤ h^5 := by
    rw [Int.cast_mul,abs_mul,abs_of_pos hd] at h0
    rw [abs_div,abs_of_pos hq,div_le_iff₀ hq]
    exact le_of_mul_le_mul_left ((h0.trans hB).trans_eq (by ring)) hd
  have he : x+y+z=p.q := f.lin
  have eq : (x:ℝ)/p.q + (y:ℝ)/p.q + (z:ℝ)/p.q = 1 := by
    rw [← add_div,← add_div,← Int.cast_add,← Int.cast_add,he,div_self hq.ne']
  have he' : (p.d:ℝ)*p.q*((x:ℝ)/p.q*((y:ℝ)/p.q)*((z:ℝ)/p.q)) = ((t.u*t.v*t.w:ℤ):ℝ) := by
    have hk : (p.q:ℝ)^2 = (p.d:ℝ)*(p.a*p.b*p.c:ℝ) := by exact_mod_cast hp.key
    field_simp
    rw [hk]
    dsimp [x,y,z,t,liftPair]; push_cast; ring
  have hprod : |(x:ℝ)/p.q*((y:ℝ)/p.q)*((z:ℝ)/p.q)| ≤ h^5 := by
    have h0 : |((t.u*t.v*t.w:ℤ):ℝ)| ≤ B := f.ht 0
    rw [← he',abs_mul,abs_of_pos (mul_pos hd hq)] at h0
    exact le_of_mul_le_mul_left (h0.trans hB) (mul_pos hd hq)
  have hn : t.u ≠ 0 ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 := by
    obtain ⟨huv,hw⟩ := mul_ne_zero_iff.mp f.nz
    exact ⟨(mul_ne_zero_iff.mp huv).1,(mul_ne_zero_iff.mp huv).2,hw⟩
  have transfer {l s : ℝ} (hb : box l s ((x:ℝ)/p.q) ((y:ℝ)/p.q) ((z:ℝ)/p.q)) : zone p l s v := by
    simp only [box,abs_div,abs_of_pos hq,div_le_iff₀ hq] at hb
    rcases hb with ⟨hx,hy,hz,hx'|hy'|hz'⟩
    · exact Or.inl ⟨he,hn,hx',hy,hz⟩
    · exact Or.inr (Or.inr ⟨he,hn,hx,hy',hz⟩)
    · exact Or.inr (Or.inl ⟨he,hn,hx,hy,hz'⟩)
  rcases boxes hh eq (aux (f.ht 1)) (aux (f.ht 2)) (aux (f.ht 3)) hprod with H|H|H
  · exact Or.inl (transfer H)
  · exact Or.inr (Or.inl (transfer H))
  · exact Or.inr (Or.inr (transfer H))

/- A uniform bound including the cusp: for a valid frame, h, T ≥ 1 and B ≤ d q h⁵, the area
term is 7488 d h⁴. The remaining short-vector term is on a single projection. -/
private theorem patch_bound {h : ℝ} (hp : Valid p) (hh : 1 ≤ h) (hB : B ≤ (p.d : ℝ) * p.q * h ^ 5)
    (hT : 1 ≤ T) : ( (patch B p).card:ℝ) ≤
      7488*p.d*h^4 + 36*T*(1+err p (h^5) T) := by
  have h0 := zero_lt_one.trans_le hh
  have h2 : h^2 ≤ h^5 := pow_le_pow_right₀ hh (by decide)
  have h3 : h^3 ≤ h^5 := pow_le_pow_right₀ hh (by decide)
  have ha := zone_card (L := 4*h^2) (S := h^2) (H := h^5) hp hT
    (by positivity) (by nlinarith) (by linarith)
  have hb := zone_card (L := 4*h^3) (S := h) (H := h^5) hp hT
    h0.le (by linarith [show h ≤ h^3 from le_self_pow₀ hh (by decide)]) (by linarith)
  have hc := zone_card (L := 4*h^5) (S := h⁻¹) (H := h^5) hp hT
    (by positivity) (by linarith [inv_le_one_of_one_le₀ hh,one_le_pow₀ (n := 5) hh]) le_rfl
  apply (union3 (patch B p) _ _ _ (fun _ => patch_boxes hp hh hB) _ _ _ ha hb hc).trans
  apply le_of_eq
  field_simp
  ring

end Cusp

namespace Average

noncomputable def tau (a : ℤ) := (a.natAbs.divisors.card:ℝ)

private lemma tau_mul (a b : ℤ) : tau (a*b) ≤ tau a * tau b := by
  unfold tau
  rw [Int.natAbs_mul]
  exact_mod_cast MetaMathlibExt.DirichletPolynomial.card_divisors_mul_le a.natAbs b.natAbs

private lemma tau_sqrt {a : ℤ} (ha : 0 < a) : tau a ≤ 2*Real.sqrt (a:ℝ) := by
  simpa only [tau,Nat.cast_natAbs,abs_of_pos
      ha] using MetaMathlibExt.card_divisors_le_two_mul_sqrt a.natAbs

noncomputable def upto (U : ℝ) := Icc 1 ⌊U⌋₊

private lemma upto_mem {v : ℕ} {U : ℝ} : v ∈ upto U ↔ 0 < v ∧ (v:ℝ) ≤ U := by
  rw [upto,mem_Icc]
  exact and_congr_right fun hv => Nat.le_floor_iff' (by omega)

private lemma harmonic_bound {U : ℝ} (hu : 1 ≤ U) :
    ∑ i ∈ upto U, (i:ℝ)⁻¹ ≤ 1 + Real.log U := by
  have h := harmonic_le_one_add_log ⌊U⌋₊
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  apply h.trans
  have h' : 0 < ⌊U⌋₊ := Nat.floor_pos.mpr hu
  exact add_le_add le_rfl (Real.log_le_log (by positivity) (Nat.floor_le (by linarith)))

noncomputable def triples (U : ℝ) :=
  ((upto U) ×ˢ (upto U)).sigma (fun v => upto (U / v.1 / v.2))

private lemma triples_card {U : ℝ} (hu : 1 ≤ U) :
    ((triples U).card:ℝ) ≤ U * (1+Real.log U)^2 := by
  have h0 := zero_lt_one.trans_le hu
  unfold triples
  rw [card_sigma,Nat.cast_sum,sum_product]
  calc
    _ ≤ ∑ i ∈ upto U, ∑ j ∈ upto U, U*(i:ℝ)⁻¹*(j:ℝ)⁻¹ := by
      apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
      simp only [upto,Nat.card_Icc,Nat.add_sub_cancel,← div_eq_mul_inv]
      exact Nat.floor_le (by positivity)
    _ = U * (∑ i ∈ upto U, (i:ℝ)⁻¹)^2 := by
      simp_rw [← mul_sum]
      rw [← sum_mul,← mul_sum,sq,mul_assoc]
    _ ≤ _ := by gcongr; exact harmonic_bound hu

private lemma tau_square_sum {U : ℝ} (hu : 1 ≤ U) (S : Finset ℤ)
    (hS : ∀ l ∈ S, 0 < l ∧ (l : ℝ) ≤ U) :
    ∑ l ∈ S, tau (l^2) ≤ U * (1+Real.log U)^2 := by
  let T : Finset (Σ _ : ℤ, ℕ) := S.sigma fun l => (l^2:ℤ).natAbs.divisors
  let f : (Σ _ : ℕ × ℕ, ℕ) → (Σ _ : ℤ, ℕ) :=
    fun ⟨(i,j),k⟩ => ⟨(i:ℤ)*j*k,i*j^2⟩
  have hs : T ⊆ (triples U).image f := by
    rintro ⟨l,d⟩ h
    obtain ⟨hl,hd⟩ := mem_sigma.mp h
    change d ∈ (l^2:ℤ).natAbs.divisors at hd
    obtain ⟨hl,hle⟩ := hS l hl
    have hd' := Nat.pos_of_mem_divisors hd
    have hdv : (d:ℤ) ∣ l^2 := Int.natCast_dvd.mpr (Nat.mem_divisors.mp hd).1
    obtain ⟨i,j,h⟩ := leg_exists (by exact_mod_cast hd') hdv
    have hij : i*j ∣ l := h.gc ▸ gcd_dvd_right _ _
    obtain ⟨k,hk⟩ := hij
    have hi := h.hi
    have hj := h.hl
    have hk' := Int.pos_of_mul_pos_right (hk ▸ hl : 0 < i*j*k) (mul_pos hi hj)
    have e1 : (i.toNat:ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg hi.le
    have e2 : (j.toNat:ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj.le
    have e3 : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk'.le
    refine mem_image.mpr ⟨⟨(i.toNat,j.toNat),k.toNat⟩,mem_sigma.mpr ⟨mem_product.mpr
      ⟨upto_mem.mpr ⟨by dsimp; omega,?_⟩,upto_mem.mpr ⟨by dsimp; omega,?_⟩⟩,
        upto_mem.mpr ⟨by dsimp; omega,?_⟩⟩,?_⟩
    · dsimp; rw [e1]
      have hb := Int.le_of_dvd hl (show i ∣ l
          by rw [hk]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      exact le_trans (by exact_mod_cast hb) hle
    · dsimp; rw [e2]
      have hb := Int.le_of_dvd hl (show j ∣ l
          by rw [hk]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      exact le_trans (by exact_mod_cast hb) hle
    · dsimp; rw [e1,e2,e3,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
      rw [hk] at hle; push_cast at hle; convert hle using 1; ring
    · have ed : i.toNat*j.toNat^2 = d := by
        apply Int.ofNat_inj.mp
        push_cast; rw [Int.toNat_of_nonneg hi.le,Int.toNat_of_nonneg hj.le,h.eq]
      dsimp [f]; rw [Int.toNat_of_nonneg hi.le,Int.toNat_of_nonneg hj.le,Int.toNat_of_nonneg hk'.le,
        ed,hk]
  have hb := (card_le_card hs).trans card_image_le
  have hb' : (T.card:ℝ) ≤ ((triples U).card:ℝ) := by exact_mod_cast hb
  dsimp [T] at hb'
  rw [card_sigma,Nat.cast_sum] at hb'
  exact hb'.trans (triples_card hu)

open Cusp Grid

variable {i l r : ℤ} {M N H T : ℝ}

def put (r i j k l : ℤ) (v : Pair) : Spine := ⟨r,i,j,k,l,v.1,v.2⟩

def First (s : Spine) := Good s ∧ s.frame.a ≤ s.frame.b ∧ s.frame.a ≤ s.frame.c

structure InRange (M N : ℝ) (v : Pair) : Prop where
  lo : M ≤ (v.1:ℝ)
  hi : (v.1:ℝ) ≤ 2*M
  lo' : N ≤ (v.2:ℝ)
  hi' : (v.2:ℝ) ≤ 2*N

private lemma first_gcd (h : First (put r i j k l v)) :
    IsRelPrime (i*l^2) j ∧ IsRelPrime (i*l^2) k ∧ IsRelPrime (i*l^2) (v.1*v.2) ∧ Reduced v := by
  have ha : IsRelPrime (i*l^2) (j*v.1^2) := h.1.valid.ab
  have hb : IsRelPrime (i*l^2) (k*v.2^2) := h.1.valid.ac
  rw [sq v.1] at ha
  rw [sq v.2] at hb
  exact ⟨ha.of_mul_right_left,hb.of_mul_right_left,
    ha.of_mul_right_right.of_mul_right_left.mul_right hb.of_mul_right_right.of_mul_right_left,
    h.1.hm,h.1.hn,h.1.bc.of_mul_left_right.of_mul_right_right⟩

private lemma scale_sqrt {j k l : ℝ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 0 ≤ l)
    (hM : 0 < M) (hN : 0 < N) (ha : l ≤ j * (2 * M) ^ 2) (hb : l ≤ k * (2 * N) ^ 2) :
    8*(2*M)*N+l ≤ 20*Real.sqrt (j*k)*M*N := by
  have one : 1 ≤ Real.sqrt (j*k) := Real.one_le_sqrt.mpr (by nlinarith)
  have h : l ≤ 4 * Real.sqrt (j*k) * M*N := by
    apply le_of_sq_le_sq _ (by positivity)
    calc l^2 ≤ j*(2*M)^2 * (k*(2*N)^2) := by rw [sq l]; gcongr
         _ = _ := by simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ j*k)]; ring
  linarith [mul_le_mul_of_nonneg_right one (mul_pos hM hN).le]

private lemma first_tau (h : First (put r i j k l v)) (hM : 0 < M) (hN : 0 < N)
    (hv : InRange M N v) :
    tau (i*l^2) * (8*(2*M)*N+(↑(i*l^2):ℝ)) ≤
      40 * Real.sqrt (↑(r^2*(i*j*k)):ℝ) * tau (l^2) * M * N := by
  have hr : 0 < r := h.1.hr
  have hi : 0 < i := h.1.hi
  have hj : 0 < j := h.1.hj
  have hk : 0 < k := h.1.hk
  have hl : 0 < l := h.1.hl
  have hm : 0 < v.1 := h.1.hm
  have hn : 0 < v.2 := h.1.hn
  have ha : (↑(i*l^2):ℝ) ≤ (j:ℝ)*v.1^2 := by exact_mod_cast (show i*l^2 ≤ j*v.1^2 from h.2.1)
  have hb : (↑(i*l^2):ℝ) ≤ (k:ℝ)*v.2^2 := by exact_mod_cast (show i*l^2 ≤ k*v.2^2 from h.2.2)
  have h1 := scale_sqrt (j := j) (k := k) (l := ↑(i*l^2:ℤ))
    (by exact_mod_cast (show 1 ≤ j from hj)) (by exact_mod_cast (show 1 ≤ k from hk))
    (by positivity) hM hN (ha.trans (by gcongr; exact hv.hi)) (hb.trans (by gcongr; exact hv.hi'))
  have h2 := (tau_mul i (l^2)).trans (mul_le_mul_of_nonneg_right (tau_sqrt hi)
      (by unfold tau; positivity))
  have h3 : Real.sqrt (i:ℝ) * Real.sqrt ((j:ℝ)*k) ≤ Real.sqrt (↑(r^2*(i*j*k)):ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    push_cast
    rw [← mul_assoc (i:ℝ)]
    exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ r from hr)))
  apply (mul_le_mul h2 h1 (by positivity) (by unfold tau; positivity)).trans
  calc
    _ = 40 * (Real.sqrt (i:ℝ) * Real.sqrt ((j:ℝ)*k)) * tau (l^2)*M*N := by ring
    _ ≤ _ := by unfold tau; gcongr

noncomputable def width (H T M N : ℝ) (r i k l : ℤ) :=
  32*H*r*i*k*l*N/M/T

private lemma width_bound (hM : 0 < M) (hN : 0 < N) (hH : 0 ≤ H) (hT : 0 < T)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hr : 0 < r) (hl : 0 < l)
    {m n q : ℤ} (hm : M ≤ m) (hn : (n : ℝ) ≤ 2 * N) (hn' : 0 < n)
    (he : q = r * ((i * l) * (j * m) * (k * n))) :
    side q (j*m^2) (8*H)/T ≤ width H T M N r i k l := by
  have hm' := hM.trans_le hm
  rw [he]
  dsimp [side,width]; push_cast
  calc
    _ = 16*H*r*i*k*l*n/m/T := by field_simp; ring
    _ ≤ 16*H*r*i*k*l*(2*N)/M/T := by gcongr
    _ = _ := by ring

private lemma err_le (hM : 0 < M) (hN : 0 < N) (hH : 0 ≤ H) (hT : 0 < T)
    (h : First (put r i j k l v)) (hv : InRange M N v) :
    err (put r i j k l v).frame H T ≤
      short (i*l^2) j k (width H T M N r i k l) (width H T N M r i j l) v := by
  have g := h.1
  rw [← offAxis_short (first_gcd h).2.2.1]
  apply Nat.cast_le.mpr
  apply offAxis_mono
  · exact width_bound hM hN hH hT g.hi g.hj g.hk g.hr g.hl hv.lo hv.hi' g.hn rfl
  · apply width_bound hN hM hH hT g.hi g.hk g.hj g.hr g.hl hv.lo' hv.hi g.hm
    dsimp [Spine.frame,put]; ring

def den (r i j k : ℤ) := r^2*(i*j*k)

theorem err_average (hM : 0 < M) (hN : 0 < N) (hH : 0 ≤ H) (hT : 0 < T)
    (S : Finset Pair) (h : ∀ v ∈ S, First (put r i j k l v) ∧ InRange M N v) :
    (∑ v ∈ S, err (put r i j k l v).frame H T) ≤
    163840 * H^2 / T^2 * (den r i j k:ℝ) * Real.sqrt (den r i j k:ℝ) * tau (l^2)*M*N := by
  rcases S.eq_empty_or_nonempty with he|⟨w,hw⟩
  · rw [he,sum_empty]
    rcases le_total 0 (den r i j k:ℝ) with h|h
    · unfold tau; positivity
    · rw [Real.sqrt_eq_zero_of_nonpos h]; simp
  obtain ⟨hg,hrg⟩ := h w hw
  have hr : 0 < r := hg.1.hr
  have hi : 0 < i := hg.1.hi
  have hj : 0 < j := hg.1.hj
  have hk : 0 < k := hg.1.hk
  have hl : 0 < l := hg.1.hl
  have ha : (0:ℤ) < i*l^2 := by positivity
  have ha' : (0:ℝ) < ↑(i*l^2:ℤ) := by positivity
  let X := width H T M N r i k l
  let Y := width H T N M r i j l
  have hx : 0 ≤ X := by unfold X width; positivity
  have hy : 0 ≤ Y := by unfold Y width; positivity
  have hv := first_gcd hg
  have hb := short_average (mul_pos (by norm_num : (0:ℝ)<2) hM) hN hx hy ha hv.1 hv.2.1 S
    (fun v hv => by
      obtain ⟨hg,hr⟩ := h v hv
      exact ⟨(first_gcd hg).2.2.2,hr.hi,hr.lo',hr.hi'⟩)
  apply (sum_le_sum (s := S) (fun v hv => err_le hM hN hH hT (h v hv).1 (h v hv).2)).trans
  apply le_of_mul_le_mul_right _ ha'
  apply hb.trans
  rw [mul_assoc (4*X*Y)]
  apply (mul_le_mul_of_nonneg_left (first_tau hg hM hN hrg) (by positivity : 0 ≤ 4*X*Y)).trans
  apply le_of_eq
  unfold X Y width den
  push_cast
  field_simp
  ring

noncomputable def seg (X : ℝ) := Icc ⌈X⌉ ⌊2*X⌋

lemma mem_seg {X : ℝ} : x ∈ seg X ↔ X ≤ x ∧ (x:ℝ) ≤ 2*X := by
  rw [seg,mem_Icc,Int.ceil_le,Int.le_floor]

lemma seg_card {X : ℝ} (hX : 0 < X) : ((seg X).card:ℝ) ≤ 2*X := by
  have hs : seg X ⊆ Icc (1:ℤ) ⌊2*X⌋ := by
    intro v hv
    obtain ⟨hl,hu⟩ := mem_seg.mp hv
    have h : 0 < v := by exact_mod_cast hX.trans_le hl
    exact mem_Icc.mpr ⟨h,Int.le_floor.mpr hu⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  have hm := Int.floor_nonneg.mpr (show 0 ≤ 2*X by positivity)
  rw [Int.card_Icc,add_sub_cancel_right,← Int.cast_natCast,Int.toNat_of_nonneg hm]
  exact Int.floor_le _

/- Upper bound in a partially summed block, with two square variables free. -/
private theorem pair_est {A Z h : ℝ} (hM : 0 < M) (hN : 0 < N) (hA : 1 ≤ A)
    (hZ : 1 ≤ Z) (hh : 1 ≤ h) (S : Finset Pair)
    (hs : ∀ v ∈ S, First (put r i j k l v) ∧ InRange M N v ∧
      B ≤ ((put r i j k l v).weight : ℝ) * h ^ 5 ∧ (den r i j k : ℝ) ≤ A ^ 4) :
    ∑ v ∈ S, ((patch B (put r i j k l v).frame).card:ℝ) ≤
      6000000*M*N*(A^4*h^4 + A^3*h^5*Z + A^3*h^5/Z * tau (l^2)) := by
  have ha := zero_lt_one.trans_le hA
  have hz := zero_lt_one.trans_le hZ
  have h0 := zero_lt_one.trans_le hh
  have htau : 0 ≤ tau (l^2) := by unfold tau; positivity
  rcases S.eq_empty_or_nonempty with he|⟨v,hv⟩
  · rw [he,sum_empty]; positivity
  let D : ℝ := den r i j k
  have hd : 0 < D := by unfold D; exact_mod_cast (show 0 < den r i j k from (hs v hv).1.1.valid.hd)
  have hD : D ≤ A^4 := (hs v hv).2.2.2
  let T := A^3*h^5*Z
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_pow₀ hh)) hZ
  have ht' := zero_lt_one.trans_le ht
  have hc : (S.card:ℝ) ≤ 4*M*N := by
    have sub : S ⊆ seg M ×ˢ seg N := by
      intro u hu
      have he := (hs u hu).2.1
      exact mem_product.mpr ⟨mem_seg.mpr ⟨he.lo,he.hi⟩,mem_seg.mpr ⟨he.lo',he.hi'⟩⟩
    apply (Nat.cast_le.mpr (card_le_card sub)).trans
    rw [card_product,Nat.cast_mul]
    apply (mul_le_mul (seg_card hM) (seg_card hN) (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have he := err_average (r := r) (i := i) (j := j) (k := k) (l := l)
    hM hN (show 0 ≤ h^5 by positivity) ht' S (fun w hw => ⟨(hs w hw).1,(hs w hw).2.1⟩)
  have hsqrt : Real.sqrt D ≤ A^2 := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity,by rw [← pow_mul]; exact hD⟩
  calc
    _ ≤ ∑ w ∈ S, (7488*D*h^4 + 36*T + 36*T*err (put r i j k l w).frame (h^5) T) := by
      apply sum_le_sum
      intro w hw
      have g := (hs w hw).1.1.valid
      have hw' := (hs w hw).2.2.1
      rw [Spine.weight,Int.cast_mul] at hw'
      apply (patch_bound g hh hw' ht).trans
      change 7488*D*h^4 + _ ≤ _
      exact le_of_eq (by ring)
    _ ≤ 4*M*N * (7488*A^4*h^4 + 36*T) +
        36*T*(163840*(h^5)^2/T^2*A^4*A^2*tau (l^2)*M*N) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      apply add_le_add
      · gcongr
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply he.trans
        change 163840*(h^5)^2/T^2*D*Real.sqrt D*tau (l^2)*M*N ≤ _
        gcongr
    _ ≤ _ := by
      have eq : 36*T*(163840*(h^5)^2/T^2*A^4*A^2*tau (l^2)*M*N) =
          5898240*M*N*(A^3*h^5/Z*tau (l^2)) := by unfold T; field_simp; ring
      rw [eq]
      unfold T
      linarith only [show 0 ≤ M*N*A^4*h^4 by positivity,
        show 0 ≤ M*N*A^3*h^5*Z by positivity,show 0 ≤ M*N*(A^3*h^5/Z*tau (l^2)) by positivity]

def Fits (R I J K L M N : ℝ) (s : Spine) :=
  s.r ∈ seg R ∧ s.i ∈ seg I ∧ s.j ∈ seg J ∧ s.k ∈ seg K ∧
  s.l ∈ seg L ∧ s.m ∈ seg M ∧ s.n ∈ seg N

structure Shell (B A h : ℝ) (s : Spine) : Prop where
  good : Good s
  wt : B ≤ (s.weight:ℝ)*h^5
  d : (s.frame.d:ℝ) ≤ A^4

noncomputable def mass (B : ℝ) (s : Spine) := ((patch B s.frame).card : ℝ)

variable {R I J K L A Z h : ℝ}

lemma tau_seg {L Z : ℝ} (hL : 0 < L) (hZ : 1 ≤ Z) (hlog : 1 + Real.log (2 * L) ≤ Z) :
    ∑ l ∈ seg L, tau (l^2) ≤ 2*L*Z^2 := by
  rcases le_or_gt 1 (2*L) with h|h
  · apply (tau_square_sum h _ (fun l hl => ⟨by exact_mod_cast hL.trans_le (mem_seg.mp hl).1,
        (mem_seg.mp hl).2⟩)).trans
    have h0 := Real.log_nonneg h
    gcongr
  · have e : seg L = ∅ := by
      apply eq_empty_of_forall_notMem
      intro l hl
      have : (0:ℤ) < l := by exact_mod_cast hL.trans_le (mem_seg.mp hl).1
      have h' : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l from this)
      exact h.not_ge (h'.trans (mem_seg.mp hl).2)
    rw [e,sum_empty]; positivity

private lemma sum_over_first (hR : 0 < R) (hI : 0 < I) (hJ : 0 < J) (hK : 0 < K)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hh : 1 ≤ h)
    (hlog : 1 + Real.log (2 * L) ≤ Z) (S : Finset Spine)
    (hs : ∀ s ∈ S, First s ∧ Fits R I J K L M N s ∧ Shell B A h s) :
    ∑ s ∈ S, mass B s ≤ 384000000 * R * I * J * K * L * M * N * (A^4*h^4 + A^3*h^5*Z) := by
  classical
  have ha := zero_lt_one.trans_le hA
  have hz := zero_lt_one.trans_le hZ
  have h0 := zero_lt_one.trans_le hh
  let U := seg R ×ˢ seg I ×ˢ seg J ×ˢ seg K
  let F := fun s : Spine => ((s.r,s.i,s.j,s.k),s.l)
  let G := fun s : Spine => (s.m,s.n)
  have hf : ∀ s ∈ S, F s ∈ U ×ˢ seg L := by
    intro s h
    obtain ⟨h1,h2,h3,h4,h5,_⟩ := (hs s h).2.1
    exact mem_product.mpr ⟨mem_product.mpr ⟨h1,mem_product.mpr ⟨h2,mem_product.mpr ⟨h3,h4⟩⟩⟩,h5⟩
  have hu : (U.card:ℝ) ≤ 16*R*I*J*K := by
    simp only [U,card_product,Nat.cast_mul]
    apply le_trans (b := 2*R*(2*I*(2*J*(2*K))))
    · have h1 := seg_card hR
      have h2 := seg_card hI
      have h3 := seg_card hJ
      have h4 := seg_card hK
      gcongr
    exact le_of_eq (by ring)
  let E (l : ℤ) := 6000000*M*N*(A^4*h^4 + A^3*h^5*Z + A^3*h^5/Z * tau (l^2))
  have he : ∑ l ∈ seg L, E l ≤ 24000000*L*M*N*(A^4*h^4 + A^3*h^5*Z) := by
    unfold E
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    apply le_trans (b := 6000000*M*N*(2*L*(A^4*h^4 + A^3*h^5*Z) + A^3*h^5/Z*(2*L*Z^2)))
    · have hh1 := seg_card hL
      have hh2 := tau_seg hL hZ hlog
      gcongr
    · field_simp
      nlinarith [show 0 ≤ A^4*h^4 by positivity]
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ z ∈ U ×ˢ seg L, E z.2 := by
      apply sum_le_sum
      rintro ⟨⟨r,i,j,k⟩,l⟩ _
      let W := S.filter fun s => F s = ((r,i,j,k),l)
      have eq (s) (hw : s ∈ W) : put r i j k l (G s) = s := by
        have e := (mem_filter.mp hw).2
        simp only [F,Prod.mk.injEq] at e
        obtain ⟨⟨e1,e2,e3,e4⟩,e5⟩ := e
        subst r; subst i; subst j; subst k; subst l; rfl
      have hinj : Set.InjOn G W := fun v hv w hw e => (eq v hv).symm.trans
        ((congrArg (put r i j k l) e).trans (eq w hw))
      have hle := pair_est (B := B) (r := r) (i := i) (j := j) (k := k) (l := l)
        hM hN hA hZ hh (W.image G) (by
          intro v hv
          obtain ⟨s,hw,rfl⟩ := mem_image.mp hv
          obtain ⟨h1,h2,h3⟩ := hs s (mem_filter.mp hw).1
          have hm := mem_seg.mp h2.2.2.2.2.2.1
          have hn := mem_seg.mp h2.2.2.2.2.2.2
          change First (put r i j k l (G s)) ∧ InRange M N (G s) ∧ _ ∧
            ((put r i j k l (G s)).frame.d:ℝ) ≤ A^4
          rw [eq s hw]
          exact ⟨h1,⟨hm.1,hm.2,hn.1,hn.2⟩,h3.wt,h3.d⟩)
      rw [sum_image hinj] at hle
      apply le_trans _ hle
      exact sum_le_sum fun s hw => le_of_eq (by rw [eq s hw]; rfl)
    _ = U.card * ∑ l ∈ seg L, E l := by simp only [sum_product,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
      apply le_trans (mul_le_mul_of_nonneg_right hu (by positivity))
      exact le_of_eq (by ring)

def rot (s : Spine) : Spine := ⟨s.r,s.j,s.k,s.i,s.m,s.n,s.l⟩

def cycleP (p : Frame) : Frame := ⟨p.q,p.d,p.b,p.c,p.a⟩

lemma rot_frame (s : Spine) : (rot s).frame = cycleP s.frame := by
  apply Frame.ext <;> dsimp [rot,cycleP,Spine.frame] <;> ring

lemma rot_good (g : Good s) : Good (rot s) := by
  exact ⟨g.hr,g.hj,g.hk,g.hi,g.hm,g.hn,g.hl,
    show IsRelPrime s.r (s.m*s.n*s.l) by rw [show s.m*s.n*s.l=s.l*s.m*s.n by ring]; exact g.cop,
    g.bc,g.ab.symm,g.ac.symm⟩

private lemma rot_fiber (f : Fiber B p t) : Fiber B (cycleP p) ⟨t.v,t.w,t.u⟩ := by
  have e : t.v*t.w*t.u = t.u*t.v*t.w := by ring
  refine ⟨?_,e.symm ▸ f.nz,?_,?_,?_,f.ca,?_⟩
  · dsimp [cycleP]; linarith [f.lin]
  · dsimp [cycleP]; rw [e]; exact f.cop
  · dsimp [cycleP]; rw [mul_comm t.w]; exact f.cb
  · dsimp [cycleP]; rw [mul_comm t.v]; exact f.cc
  · intro i; fin_cases i
    · change |((t.v*t.w*t.u:ℤ):ℝ)| ≤ B; rw [e]; exact f.ht 0
    · exact f.ht 2
    · exact f.ht 3
    · exact f.ht 1

open Classical in
lemma mass_rot_le (g : Good s) : mass B s ≤ mass B (rot s) := by
  unfold mass
  apply Nat.cast_le.mpr
  rw [rot_frame]
  apply card_le_card_of_injOn (fun v : Pair => (v.2,(liftPair s.frame v).u))
  · intro v hv
    have f : Fiber B s.frame (liftPair s.frame v) := (mem_filter.mp hv).2
    have h := (rot_good g).valid
    rw [rot_frame] at h
    exact in_patch h (rot_fiber f)
  · intro v hv w hw e
    have f : Fiber B s.frame (liftPair s.frame v) := (mem_filter.mp hv).2
    have f' : Fiber B s.frame (liftPair s.frame w) := (mem_filter.mp hw).2
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have eq : s.frame.a*(liftPair s.frame v).u + s.frame.b*v.1+s.frame.c*v.2 = s.frame.q := f.lin
    have eq' : s.frame.a*(liftPair s.frame w).u + s.frame.b*w.1+s.frame.c*w.2 = s.frame.q := f'.lin
    rw [e1,e2] at eq
    exact Prod.ext (mul_left_cancel₀ g.valid.hb.ne'
        (by linarith : s.frame.b*v.1 = s.frame.b*w.1)) e1

private lemma rot_shell (hs : Shell B A h s) : Shell B A h (rot s) := by
  refine ⟨rot_good hs.good,?_,?_⟩
  · rw [Spine.weight,rot_frame]; exact hs.wt
  · rw [rot_frame]; exact hs.d

lemma rot_fits (hs : Fits R I J K L M N s) : Fits R J K I M N L (rot s) := by
  obtain ⟨u,v,w,x,y,z,t⟩ := hs
  exact ⟨u,w,x,v,z,t,y⟩

open Classical in
private lemma sum_rot {S : Finset Spine} (g : ∀ s ∈ S, Good s) :
    ∑ s ∈ S, mass B s ≤ ∑ s ∈ S.image rot, mass B s := by
  have hi : Function.Injective rot := Function.LeftInverse.injective
    (show Function.LeftInverse (fun s => rot (rot s)) rot from fun _ => rfl)
  rw [sum_image hi.injOn]
  exact sum_le_sum fun s hs => mass_rot_le (g s hs)

open Classical in
private lemma shell_sum (hR : 0 < R) (hI : 0 < I) (hJ : 0 < J) (hK : 0 < K)
    (hL : 0 < L) (hM : 0 < M) (hN : 0 < N) (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hh : 1 ≤ h)
    (hl : 1 + Real.log (2 * L) ≤ Z) (hm : 1 + Real.log (2 * M) ≤ Z) (hn : 1 + Real.log (2 * N) ≤ Z)
    (S : Finset Spine) (hs : ∀ s ∈ S, Fits R I J K L M N s ∧ Shell B A h s) :
    ∑ s ∈ S, mass B s ≤ 1152000000 * R * I * J * K * L * M * N * (A^4*h^4 + A^3*h^5*Z) := by
  let S₁ := S.filter First
  let S₂ := S.filter (fun s => First (rot s))
  let S₃ := S.filter (fun s => First (rot (rot s)))
  have hsub : S ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro s hs'
    have g := (hs s hs').2.good
    simp only [S₁,S₂,S₃,mem_union,mem_filter,hs',true_and,First,g,rot_good g,rot_good (rot_good g),
      rot_frame,cycleP]
    omega
  have h1 := sum_over_first hR hI hJ hK hL hM hN hA hZ hh hl S₁
    (fun s h => ⟨(mem_filter.mp h).2,hs s (mem_filter.mp h).1⟩)
  have h2 := sum_over_first hR hJ hK hI hM hN hL hA hZ hh hm (S₂.image rot) (B := B) (by
    intro z hz
    obtain ⟨s,h,rfl⟩ := mem_image.mp hz
    obtain ⟨f,g⟩ := hs s (mem_filter.mp h).1
    exact ⟨(mem_filter.mp h).2,rot_fits f,rot_shell g⟩)
  have h3 := sum_over_first hR hK hI hJ hN hL hM hA hZ hh hn ((S₃.image rot).image rot) (B := B) (by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨s,h,rfl⟩ := mem_image.mp hw
    obtain ⟨f,g⟩ := hs s (mem_filter.mp h).1
    exact ⟨(mem_filter.mp h).2,rot_fits (rot_fits f),rot_shell (rot_shell g)⟩)
  have h2' := (sum_rot (S := S₂) (fun _ h => (hs _ (mem_filter.mp h).1).2.good)).trans h2
  have hg : ∀ s ∈ S₃, Good s := fun _ h => (hs _ (mem_filter.mp h).1).2.good
  have hg' : ∀ s ∈ S₃.image rot, Good s := by
    intro z hz; obtain ⟨s,h,rfl⟩ := mem_image.mp hz; exact rot_good (hg s h)
  have h3' := (sum_rot hg).trans ((sum_rot hg').trans h3)
  have hnn : ∀ s, 0 ≤ mass B s := fun _ => Nat.cast_nonneg _
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hnn s)).trans
  have hu (U V : Finset Spine) : ∑ s ∈ U ∪ V, mass B s ≤
      ∑ s ∈ U, mass B s + ∑ s ∈ V, mass B s := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hnn _)
  apply (hu (S₁ ∪ S₂) S₃).trans
  apply (add_le_add ((hu S₁ S₂).trans (add_le_add h1 h2')) h3').trans
  exact le_of_eq (by ring)

noncomputable def rho := Real.exp (Real.log 2 / 5)

private lemma rho_five : rho^5 = 2 := by
  unfold rho
  rw [← Real.exp_nat_mul]
  norm_num
  rw [show 5*(Real.log 2/5) = Real.log 2 by ring,Real.exp_log (by norm_num)]

lemma rho_one : 1 < rho := Real.one_lt_exp_iff.mpr
  (div_pos (Real.log_pos (by norm_num)) (by norm_num))

noncomputable def scale (n : ℕ) := rho^(n+1)

private lemma scale_one (n : ℕ) : 1 ≤ scale n := one_le_pow₀ rho_one.le
private lemma scale_five (n : ℕ) : scale n ^ 5 = 2^(n+1) := by
  rw [scale,← pow_mul,Nat.mul_comm,pow_mul,rho_five]

private lemma sum_scale (n : ℕ) : ∑ i ∈ range n, (scale i)⁻¹ ≤ 1/(rho-1) := by
  have h := rho_one
  apply (le_div_iff₀ (by linarith : 0 < rho-1)).mpr
  rw [sum_mul]
  have eq (i : ℕ) : (scale i)⁻¹*(rho-1) = (rho^i)⁻¹ - (rho^(i+1))⁻¹ := by
    have hp : 0 < rho := by linarith
    unfold scale; rw [pow_succ]; field_simp
  simp_rw [eq]
  rw [sum_range_sub' (fun i => (rho^i)⁻¹),pow_zero,inv_one]
  have h0 : 0 < rho := by linarith
  exact sub_le_self _ (by positivity)

private lemma locate {U : ℝ} (hu : 1 + Real.log (2 * U) ≤ Z) (hn : 1 ≤ (x : ℝ)) (hx : (x : ℝ) ≤ U) :
    ∃ i ∈ range (⌊Z/Real.log 2⌋₊+1), x ∈ seg (U/scale i^5) := by
  have h := zero_lt_one.trans_le hn
  have u := h.trans_le hx
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near ((one_le_div h).mpr hx) (by norm_num : (1:ℝ) < 2)
  have ht := (le_div_iff₀ h).mp hi
  have hle := (le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^i) hn).trans ht
  have hb := Real.log_le_log (by positivity) (hle.trans (by linarith : U ≤ 2*U))
  rw [Real.log_pow] at hb
  refine ⟨i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
    ((le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)))),?_⟩
  rw [mem_seg,scale_five]
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm]; exact ((div_lt_iff₀ h).mp hj).le
  · rw [pow_succ,← mul_div_assoc,le_div_iff₀ (by positivity)]; linarith

noncomputable def baseWeight (R I J K L M : ℝ) := R^3*I^2*J^2*K^2*L*M

structure Block (B R I J K L M Z A U : ℝ) : Prop where
  r : 0 < R
  i : 0 < I
  j : 0 < J
  k : 0 < K
  l : 0 < L
  m : 0 < M
  z : 1 ≤ Z
  a : 1 ≤ A
  u : 0 < U
  logL : 1 + Real.log (2*L) ≤ Z
  logM : 1 + Real.log (2*M) ≤ Z
  logU : 1 + Real.log (2*U) ≤ Z
  d : A^4 = (2*R)^2*((2*I)*(2*J)*(2*K))
  wt : baseWeight R I J K L M * U = 3*B

def Local (R I J K L M : ℝ) (s : Spine) :=
  s.r ∈ seg R ∧ s.i ∈ seg I ∧ s.j ∈ seg J ∧ s.k ∈ seg K ∧ s.l ∈ seg L ∧ s.m ∈ seg M

variable {U : ℝ}

lemma weight_mono (g : Good s) (hR : 0 < R) (hI : 0 < I) (hJ : 0 < J) (hK : 0 < K)
    (hL : 0 < L) (hM : 0 < M) (f : Local R I J K L M s) :
    baseWeight R I J K L M * s.n ≤ s.weight ∧
    (s.frame.d:ℝ) ≤ (2*R)^2*((2*I)*(2*J)*(2*K)) := by
  have hr := g.hr
  have hi := g.hi
  have hj := g.hj
  have hk := g.hk
  have hn := g.hn
  have hl := g.hl
  have hm := g.hm
  simp only [Local,mem_seg] at f
  obtain ⟨⟨r1,r2⟩,⟨i1,i2⟩,⟨j1,j2⟩,⟨k1,k2⟩,⟨l1,_⟩,⟨m1,_⟩⟩ := f
  rw [Spine.weight_eq]
  dsimp [baseWeight,Spine.frame]; push_cast
  constructor <;> gcongr

private lemma per_shell (b : Block B R I J K L M Z A U) (n : ℕ) (S : Finset Spine)
    (hs : ∀ s ∈ S, Good s ∧ Local R I J K L M s ∧ s.n ∈ seg (U / scale n ^ 5)) :
    ∑ s ∈ S, mass B s ≤ 110592000000 * B * ((scale n)⁻¹ + Z/A) := by
  have hR := b.r
  have hI := b.i
  have hJ := b.j
  have hK := b.k
  have hL := b.l
  have hM := b.m
  have hU := b.u
  have hA := zero_lt_one.trans_le b.a
  have hh := zero_lt_one.trans_le (scale_one n)
  have hw : 0 < baseWeight R I J K L M := by unfold baseWeight; positivity
  have hN : 0 < U/scale n^5 := by positivity
  have hN' : U/scale n^5 ≤ U := div_le_self hU.le (one_le_pow₀ (scale_one n))
  have hz := (add_le_add (le_refl (1:ℝ)) (Real.log_le_log (mul_pos (by norm_num) hN)
    (mul_le_mul_of_nonneg_left hN' (by norm_num : (0:ℝ)≤2)))).trans b.logU
  apply le_trans (shell_sum (B := B) b.r b.i b.j b.k b.l b.m hN b.a b.z (scale_one n)
    b.logL b.logM hz S ?_)
  · have he : R*I*J*K*L*M*U*A^4 = 96*B := by
      rw [b.d]
      have hb := b.wt
      unfold baseWeight at hb; linear_combination 32*hb
    apply le_of_eq
    field_simp
    linear_combination 1152000000 * (A+Z*scale n)*he
  · intro s hv
    obtain ⟨g,f,hn⟩ := hs s hv
    obtain ⟨h1,h2⟩ := weight_mono g b.r b.i b.j b.k b.l b.m f
    obtain ⟨hr,hi,hj,hk,hl,hm⟩ := f
    refine ⟨⟨hr,hi,hj,hk,hl,hm,hn⟩,g,?_,h2.trans_eq b.d.symm⟩
    have hu := (div_le_iff₀ (by positivity : 0 < scale n^5)).mp (mem_seg.mp hn).1
    have hB : 0 < B := by nlinarith [b.wt]
    nlinarith only [hB,b.wt,mul_le_mul_of_nonneg_left hu hw.le,
      mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ scale n^5)]

noncomputable def logConst := (Real.log 2)⁻¹+1

lemma sum_shells (b : Block B R I J K L M Z A U) (hB : 0 < B) (w : ℕ) (S : Finset Spine)
    (hs : ∀ s ∈ S, Good s ∧ Local R I J K L M s ∧ (s.n : ℝ) ≤ U / 2 ^ w) :
    (∑ s ∈ S, mass B s) / B ≤
      110592000000 * ((rho^w)⁻¹ * (1/(rho-1)) + logConst * Z^2/A) := by
  have hz := zero_lt_one.trans_le b.z
  have ha := zero_lt_one.trans_le b.a
  let d := ⌊Z/Real.log 2⌋₊+1
  have hx : ∀ s ∈ S, ∃ j ∈ range d, s.n ∈ seg (U/scale (j+w)^5) := by
    intro s hs'
    obtain ⟨g,_,hn⟩ := hs s hs'
    have h1 : (1:ℝ) ≤ s.n := by exact_mod_cast (show 1 ≤ s.n from g.hn)
    have h2 := b.u
    have h3 : U/2^w ≤ U := div_le_self h2.le (one_le_pow₀ (by norm_num))
    have h4 : 1 + Real.log (2*(U/2^w)) ≤ Z := (add_le_add le_rfl
      (Real.log_le_log
          (by positivity) (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ)≤2)))).trans b.logU
    obtain ⟨j,hj,h⟩ := locate h4 h1 hn
    refine ⟨j,hj,?_⟩
    rw [scale_five,show j+w+1=w+(j+1) by omega,pow_add,← div_div]
    rwa [scale_five] at h
  choose! f hf hf' using hx
  have hrho := zero_lt_one.trans rho_one
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hd : (d:ℝ) ≤ logConst*Z := by
    dsimp [d,logConst]; push_cast
    have h := Nat.floor_le (show 0 ≤ Z/Real.log 2 by positivity)
    rw [div_eq_inv_mul] at h ⊢
    linarith [b.z]
  have hg : ∑ i ∈ range d, (scale (i+w))⁻¹ ≤ (rho^w)⁻¹ * (1/(rho-1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sum_scale d) (by positivity : 0 ≤ (rho^w)⁻¹))
    rw [mul_sum]
    exact sum_le_sum fun i _ => le_of_eq (by
      rw [scale,scale,show i+w+1=w+(i+1) by omega,pow_add,mul_inv])
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ (∑ i ∈ range d, 110592000000*B*((scale (i+w))⁻¹+Z/A)) / B := by
      apply div_le_div_of_nonneg_right _ hB.le
      apply sum_le_sum
      intro i _
      apply per_shell b (i+w)
      intro s h
      obtain ⟨hv,he⟩ := mem_filter.mp h
      exact ⟨(hs s hv).1,(hs s hv).2.1,he ▸ hf' s hv⟩
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
        mul_assoc,mul_div_assoc,mul_div_cancel_left₀ _ hB.ne']
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add hg
      apply (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ Z/A)).trans
      exact le_of_eq (by ring)

end Average

open Classical in
lemma count_as_sum (B : ℝ) : (lattice B).ncard = ∑ s ∈ bases B, (patch B s.frame).card := by
  let S : Finset (Σ _ : Spine, Pair) := (bases B).sigma (fun s => patch B s.frame)
  have hb : Set.BijOn (fun z : Σ _ : Spine, Pair => (z.1,liftPair z.1.frame z.2))
      (S : Set _) (lattice B) := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨hs,hp⟩ := mem_sigma.mp hz
      exact ⟨(mem_bases.mp hs).1,(mem_filter.mp hp).2⟩
    · rintro ⟨s,u⟩ _ ⟨s',u'⟩ _ he
      have e : s = s' := congrArg Prod.fst he
      have e' : u = u' := congrArg (fun z : Spine × Triple => (z.2.v,z.2.w)) he
      rw [e,e']
    · rintro ⟨s,t⟩ ⟨hs,f⟩
      change Good s at hs
      change Fiber B s.frame t at f
      refine ⟨⟨s,(t.v,t.w)⟩, mem_sigma.mpr ⟨mem_bases.mpr ⟨hs,f.weight_bound⟩,in_patch hs.valid
          f⟩,?_⟩
      exact Prod.ext rfl (lift_eq hs.valid f)
  rw [← hb.ncard_eq, Set.ncard_coe_finset]
  exact Finset.card_sigma _ _

noncomputable def sumCount (B : ℝ) := ∑ s ∈ bases B, ((patch B s.frame).card:ℝ)

open MeasureTheory

abbrev Space := Fin 6 → ℝ

def coords (s : Spine) : Fin 6 → ℤ := ![s.r,s.i,s.j,s.k,s.l,s.m]

noncomputable def cell (B : ℝ) (s : Spine) : Set Space :=
  Set.Icc (fun i => Real.log (coords s i) / Real.log B)
    (fun i => (Real.log (coords s i) + Real.log 2) / Real.log B)

noncomputable def localCount (B : ℝ) (x : Space) : ℝ :=
  ∑ s ∈ bases B, (cell B s).indicator (fun _ => ((patch B s.frame).card:ℝ) / B) x

private lemma cell_vol (hB : 1 < B) (s : Spine) : volume.real (cell B s) = (Real.log 2 / Real.log
    B)^6 := by
  have ht := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h := Real.log_pos hB
  unfold cell
  rw [measureReal_def,Real.volume_Icc_pi_toReal (fun i => div_le_div_of_nonneg_right
      (by linarith) h.le)]
  simp [← sub_div,div_pow]

private lemma cell_integrable (s : Spine) (C : ℝ) (B : ℝ) :
    Integrable ((cell B s).indicator (fun _ => C)) volume := by
  unfold cell
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const isCompact_Icc.measure_lt_top.ne

lemma local_integrable (B : ℝ) : Integrable (localCount B) volume :=
  integrable_finsetSum _ (fun s _ => cell_integrable s _ B)

lemma local_integral (hB : 1 < B) :
    (∫ x, localCount B x) = (Real.log 2)^6 * (sumCount B / (B * Real.log B ^ 6)) := by
  unfold localCount sumCount
  rw [integral_finsetSum _ (fun s _ => cell_integrable s _ B),Finset.sum_div,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [integral_indicator_const _ (show MeasurableSet (cell B s) from measurableSet_Icc),
    cell_vol hB,smul_eq_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

noncomputable def lastExp (x : Space) :=
  1 - 3*x 0 - 2*(x 1+x 2+x 3) - x 4 - x 5

noncomputable def qExp (x : Space) := 1 - 2*x 0 - (x 1+x 2+x 3)

def chamber : Set Space := {x | (∀ i, 0 < x i) ∧ 0 < lastExp x ∧
    x 1 + 2*x 4 < qExp x ∧ x 2 + 2*x 5 < qExp x ∧ x 3 + 2*lastExp x < qExp x}

lemma chamber_open : IsOpen chamber := by
  have hh : IsOpen {x : Space | ∀ i, 0 < x i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  unfold chamber lastExp qExp
  simp only [Set.ofPred_and]
  refine hh.inter (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)))
  all_goals apply isOpen_lt <;> fun_prop

lemma chamber_pos : 0 < volume.real chamber := by
  have hn : chamber.Nonempty := by
    refine ⟨fun _ => 1/12,?_⟩
    norm_num [chamber,lastExp,qExp]
  have hs : chamber ⊆ Set.Icc (0 : Space) (fun _ => 1) := by
    rintro x ⟨h,hn,_⟩
    refine ⟨fun i => (h i).le,?_⟩
    unfold lastExp at hn
    intro i; fin_cases i <;> simp <;> linarith [h 0,h 1,h 2,h 3,h 4,h 5]
  exact ENNReal.toReal_pos (chamber_open.measure_pos volume hn).ne'
    (measure_lt_top_mono hs isCompact_Icc.measure_lt_top).ne

noncomputable def guard1 (x : ℝ) := (Set.Ioo (0:ℝ) 3).indicator (fun t => t ^ (-(1/2):ℝ)) x

noncomputable def guard6 (x : Space) := ∏ i, guard1 (x i)

lemma guard_integrable : Integrable guard6 volume := by
  have h : Integrable guard1 volume := by
    unfold guard1
    apply (integrable_indicator_iff measurableSet_Ioo).mpr
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 3)]
    norm_num
  exact Integrable.fintype_prod (μ := fun _ => (volume : Measure ℝ)) (f := fun _ => guard1) (fun _
      => h)

end Descent

end MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal
