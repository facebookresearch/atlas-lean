/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal.Lattice

@[expose] public section

namespace MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal

namespace Descent
open Filter
variable {B : ℝ} {p : Frame} {t : Triple}
variable {s : Spine}
variable {a j k x y : ℤ} {v w z : Pair}
open Finset
namespace Grid

def lin (b c : ℤ) (v : Pair) := b*v.1 + c*v.2

def sol (a b c t : ℤ) (v : Pair) := a ∣ lin b c v - t

def near (X Y : ℝ) (v : Pair) := |(v.1:ℝ)| ≤ X ∧ |(v.2:ℝ)| ≤ Y

def mesh (a b c : ℤ) (X Y : ℝ) := ∃ u v : Pair, a ∣ lin b c u ∧ a ∣ lin b c v ∧
  near X Y u ∧ near X Y v ∧ det u v ≠ 0

def cover (a b c : ℤ) (X Y : ℝ) := ∀ t : ℤ, ∃ v, sol a b c t v ∧ near X Y v

variable {b c t₀ : ℤ} {X Y : ℝ}

private lemma sol.sub (hv : sol a b c t₀ v) (hw : sol a b c t₀ w) : a ∣ lin b c (v - w) := by
  convert dvd_sub hv hw using 1
  simp [lin]; ring

private lemma distance_bound {x y d e : ℝ}
    {r s : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ 1) (hx : |x| ≤ d) (hy : |y| ≤ e) :
    |r*x + s*y| ≤ d+e := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_mul hr hx (abs_nonneg x) zero_le_one).trans (one_mul _).le)
    ((mul_le_mul hs hy (abs_nonneg y) zero_le_one).trans (one_mul _).le)

lemma mesh.cover (hm : mesh a b c X Y) (hb : IsRelPrime a b) :
    cover a b c (2*X) (2*Y) := by
  obtain ⟨u,v,hu,hv,hU,hV,hne⟩ := hm
  have h1 : gcd a b = 1 := by
    rw [gcd_greatest (one_dvd a) (one_dvd b) (fun _ hx hy => (hb hx hy).dvd),normalize_one]
  have hbez := Int.gcd_eq_gcd_ab a b
  rw [Int.coe_gcd,h1] at hbez
  intro t
  let n := a.gcdB b * t
  have hn : a ∣ b*n - t := ⟨-a.gcdA b * t,by dsimp [n]; linear_combination -t * hbez⟩
  let D : ℝ := ↑(det u v)
  have dn : D ≠ 0 := by unfold D; exact_mod_cast hne
  let r : ℝ := (n:ℝ)*v.2 / D
  let s : ℝ := -((n:ℝ)*u.2) / D
  have er : r*u.1 + s*v.1 = n := by
    dsimp [r,s]; field_simp; unfold D det; push_cast; ring
  have es : r*u.2 + s*v.2 = 0 := by dsimp [r,s]; field_simp; ring
  have frac (x : ℝ) : |x - ⌊x⌋| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    linarith [Int.lt_floor_add_one x]
  refine ⟨(n - ⌊r⌋*u.1 - ⌊s⌋*v.1, -⌊r⌋*u.2 - ⌊s⌋*v.2),?_,?_,?_⟩
  · unfold sol
    convert dvd_sub (dvd_sub hn (dvd_mul_of_dvd_right hu ⌊r⌋)) (dvd_mul_of_dvd_right hv ⌊s⌋) using 1
    dsimp [lin]; ring
  · dsimp; push_cast
    rw [show (n:ℝ) - ⌊r⌋*u.1 - ⌊s⌋*v.1 = (r-⌊r⌋)*u.1 + (s-⌊s⌋)*v.1 by linear_combination -er,
      two_mul]
    exact distance_bound (frac r) (frac s) hU.1 hV.1
  · dsimp; push_cast
    rw [show -(⌊r⌋:ℝ)*u.2 - ⌊s⌋*v.2 = (r-⌊r⌋)*u.2 + (s-⌊s⌋)*v.2 by linear_combination -es,
      two_mul]
    exact distance_bound (frac r) (frac s) hU.2 hV.2

noncomputable def band (z X : ℝ) := Finset.Icc ⌈z⌉ ⌊z+X⌋
noncomputable def rect (z w X Y : ℝ) := band z X ×ˢ band w Y

lemma mem_band {z : ℝ} : x ∈ band z X ↔ z ≤ (x:ℝ) ∧ (x:ℝ) ≤ z+X := by
  rw [band,mem_Icc,Int.ceil_le,Int.le_floor]

private lemma band_card {z : ℝ} (h : 0 ≤ X) :
    X-1 ≤ ((band z X).card:ℝ) ∧ ((band z X).card:ℝ) ≤ X+1 := by
  have h₀ := Int.floor_le (z+X)
  have h₁ := Int.lt_floor_add_one (z+X)
  have h₂ := Int.le_ceil z
  have h₃ := Int.ceil_lt_add_one z
  have he : ⌈z⌉ ≤ ⌊z+X⌋ + 1 := by rw [Int.ceil_le]; push_cast; linarith
  have he' : ((band z X).card:ℝ) = (⌊z+X⌋:ℝ) + 1 - ⌈z⌉ := by
    unfold band; exact_mod_cast Int.card_Icc_of_le _ _ he
  rw [he']; constructor <;> linarith

private lemma band_zero {D : ℝ} (hd : 0 ≤ D) : D ≤ ((band 0 D).card:ℝ) := by
  simp only [band, Int.ceil_zero, zero_add]
  have h := Int.card_Icc_of_le 0 ⌊D⌋ (by have := Int.floor_nonneg.mpr hd; omega)
  have h' : ((Icc (0:ℤ) ⌊D⌋).card:ℝ) = (⌊D⌋:ℝ)+1-0 := by exact_mod_cast h
  rw [h',sub_zero]; exact (Int.lt_floor_add_one D).le

def mods (a : ℤ) := Finset.Ico 0 a

lemma mods_card (ha : 0 < a) : ((mods a).card:ℤ) = a := by
  simp only [mods, Int.card_Ico,sub_zero]; omega

lemma mem_mods (ha : 0 < a) (z : ℤ) : z % a ∈ mods a :=
  mem_Ico.mpr ⟨Int.emod_nonneg _ ha.ne',Int.emod_lt_of_pos _ ha⟩

lemma eq_mods {i j : ℤ} (hi : i ∈ mods a) (hj : j ∈ mods a) (h : a ∣ i - j) : i = j := by
  have e := Int.modEq_of_dvd h
  unfold Int.ModEq at e
  obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  rwa [Int.emod_eq_of_lt hi hi', Int.emod_eq_of_lt hj hj',eq_comm] at e

private lemma det_ne_of_cross {D E : ℝ} (hd : |(v.1 : ℝ)| ≤ D) (he : |(w.2 : ℝ)| ≤ E)
    (hd' : D < |(w.1 : ℝ)|) (he' : E < |(v.2 : ℝ)|) : det v w ≠ 0 := by
  intro heq
  have h : (v.1:ℝ)*w.2 = (w.1:ℝ)*v.2 := by exact_mod_cast sub_eq_zero.mp heq
  have hc := congrArg abs h
  rw [abs_mul,abs_mul] at hc
  have hlt := (mul_le_mul_of_nonneg_right (hd.trans hd'.le) (abs_nonneg (w.2:ℝ))).trans_lt
    (mul_lt_mul_of_pos_left (he.trans_lt he') ((abs_nonneg _).trans_lt (hd.trans_lt hd')))
  exact hlt.ne hc

def slice (a b c t : ℤ) (S : Finset Pair) := S.filter (fun v => a ∣ lin b c v - t)

private lemma slice_total (S : Finset Pair) (ha : 0 < a) :
    ∑ t ∈ mods a, ((slice a b c t S).card:ℤ) = (S.card:ℤ) := by
  have he (t) (ht : t ∈ mods a) : slice a b c t S = S.filter (fun v => lin b c v % a = t) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp ht
    ext v
    simp only [slice,mem_filter,← Int.modEq_iff_dvd, Int.ModEq,Int.emod_eq_of_lt hl hu,eq_comm]
  have hb := Finset.sum_fiberwise_of_maps_to (s := S) (t := mods a)
    (g := fun v => lin b c v % a) (fun _ _ => mem_mods ha _) (fun _ => (1:ℤ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hb
  rw [← hb]
  apply sum_congr rfl; intro t ht; rw [he t ht]

lemma count_transport {S T : Finset Pair} (ha : 0 < a) (hc : cover a b c X Y)
    (h : ∀ v ∈ S, ∀ w, near X Y w → v + w ∈ T) (t : ℤ) :
    ((slice a b c t S).card:ℤ) * a ≤ (T.card:ℤ) ∧
    (S.card:ℤ) ≤ ((slice a b c t T).card:ℤ) * a := by
  have mono (i j : ℤ) : ((slice a b c i S).card:ℤ) ≤ ((slice a b c j T).card:ℤ) := by
    obtain ⟨w,hw,hn⟩ := hc (j-i)
    apply Int.ofNat_le.mpr
    apply card_le_card_of_injOn (· + w) _ (add_left_injective w).injOn
    intro v hv
    obtain ⟨hs,hd⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨h v hs w hn,?_⟩
    convert dvd_add hd hw using 1
    simp [lin]; ring
  constructor
  · have hh := sum_le_sum (s := mods a) (fun j _ => mono t j)
    rw [sum_const,nsmul_eq_mul,mods_card ha,mul_comm,slice_total T ha] at hh
    exact hh
  · have hh := sum_le_sum (s := mods a) (fun j _ => mono j t)
    rw [sum_const,nsmul_eq_mul,mods_card ha,mul_comm,slice_total S ha] at hh
    exact hh

noncomputable def small (a b c : ℤ) (X Y : ℝ) :=
  (rect (-X) (-Y) (2*X) (2*Y)).filter (fun z => a ∣ lin b c z)

lemma mem_small : v ∈ small a b c X Y ↔ near X Y v ∧ a ∣ lin b c v := by
  simp [small, rect, mem_band, near, abs_le, show -X+2*X = X by ring, show -Y+2*Y = Y by ring]

noncomputable def slot (s d : ℝ) (x : ℤ) := ⌊((x:ℝ)-s)/d⌋

private lemma slot_mem {s d P : ℝ} (hd : 0 < d) (hp : X ≤ d * P) (hx : x ∈ band s X) :
    slot s d x ∈ band 0 P := by
  obtain ⟨hl,hu⟩ := mem_band.mp hx
  rw [mem_band,zero_add,slot]
  exact ⟨by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hl) hd.le),
    (Int.floor_le _).trans ((div_le_iff₀ hd).mpr (by linarith))⟩

private lemma slot_near {s d : ℝ} (hd : 0 < d) (he : slot s d x = slot s d y) :
    |((x-y:ℤ):ℝ)| ≤ d := by
  have h (z : ℤ) : (slot s d z:ℝ) * d ≤ z-s ∧ (z:ℝ)-s < ((slot s d z:ℝ)+1)*d :=
    ⟨(le_div_iff₀ hd).mp (Int.floor_le _), (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)⟩
  have hx := h x
  rw [he] at hx
  rw [Int.cast_sub,abs_le]; constructor <;> linarith [h y]

private lemma slot_bound {s t P T U V A B : ℝ} (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hU : 0 < U) (hV : 0 < V) (hx : X ≤ U * T) (hy : Y ≤ V * P)
    (S : Finset Pair) (hs : S ⊆ rect s t X Y)
    (h : ∀ v ∈ S, ∀ w ∈ S, near U V (v - w) → v - w ∈ small a b c A B) :
    (S.card:ℝ) ≤ (T+1)*(P+1)*((small a b c A B).card:ℝ) := by
  let f := fun v : Pair => (slot s U v.1, slot t V v.2)
  have hf : ∀ v ∈ S, f v ∈ rect 0 0 T P := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_product.mp (hs hv)
    exact mem_product.mpr ⟨slot_mem hU hx hm, slot_mem hV hy hn⟩
  let R := small a b c A B
  have hb : S.card ≤ R.card * (rect 0 0 T P).card := by
    apply card_le_mul_card_image_of_maps_to hf
    intro z _
    rcases (S.filter (fun x => f x = z)).eq_empty_or_nonempty with he|⟨w,hw⟩
    · rw [he,card_empty]; exact Nat.zero_le _
    obtain ⟨hw,ew⟩ := mem_filter.mp hw
    apply card_le_card_of_injOn (· - w) _ (fun _ _ _ _ he => sub_left_injective he)
    intro v hv
    obtain ⟨hv,ev⟩ := mem_filter.mp hv
    have he := ev.trans ew.symm
    exact h v hv w hw ⟨slot_near hU (congrArg Prod.fst he),slot_near hV (congrArg Prod.snd he)⟩
  rw [mul_comm,rect,card_product] at hb
  have hb' : (S.card:ℝ) ≤ ((band 0 T).card:ℝ)*(band 0 P).card*R.card := by exact_mod_cast hb
  apply hb'.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul (band_card hT).2 (band_card hP).2
    (by positivity) (by positivity)) (by positivity)

lemma thin_bound {s t P T : ℝ} (hX : 0 < X) (hY : 0 < Y) (hp : 0 < P) (ht : P ≤ T)
    (hm : ¬mesh a b c (X/P) (Y/P)) (r : ℤ) :
    ((slice a b c r (rect s t X Y)).card:ℝ) ≤
      (T+1)*(P+1)*((small a b c (X/T) (Y/T)).card:ℝ) := by
  have hT := hp.trans_le ht
  have h1 := div_le_div_of_nonneg_left hX.le hp ht
  have h2 := div_le_div_of_nonneg_left hY.le hp ht
  let S := slice a b c r (rect s t X Y)
  have hS : S ⊆ rect s t X Y := filter_subset _ _
  have hd : ∀ v ∈ S, ∀ w ∈ S, a ∣ lin b c (v-w) :=
    fun _ hv _ hw => sol.sub (mem_filter.mp hv).2 (mem_filter.mp hw).2
  by_cases h : ∀ v, a ∣ lin b c v → near (X/T) (Y/P) v → near (X/T) (Y/T) v
  · apply slot_bound (U := X/T) (V := Y/P) hp.le hT.le (by positivity) (by positivity)
      (by rw [div_mul_cancel₀ _ hT.ne']) (by rw [div_mul_cancel₀ _ hp.ne']) S hS
    exact fun v hv w hw d => mem_small.mpr ⟨h _ (hd v hv w hw) d,hd v hv w hw⟩
  · push Not at h
    obtain ⟨u,hu,⟨hx,hy⟩,hn⟩ := h
    have hu' : Y/T < |(u.2:ℝ)| := lt_of_not_ge (fun e => hn ⟨hx,e⟩)
    rw [mul_comm (T+1)]
    apply slot_bound (U := X/P) (V := Y/T) hT.le hp.le (by positivity) (by positivity)
      (by rw [div_mul_cancel₀ _ hp.ne']) (by rw [div_mul_cancel₀ _ hT.ne']) S hS
    intro v hv w hw h
    have h' := hd v hv w hw
    refine mem_small.mpr ⟨⟨?_,h.2⟩,h'⟩
    by_contra! he
    exact hm ⟨u,v-w,hu,h',⟨hx.trans h1,hy⟩,⟨h.1,h.2.trans h2⟩,det_ne_of_cross hx h.2 he hu'⟩

private lemma expand_band {s d : ℝ} (hx : x ∈ band s X) (hy : |(y : ℝ)| ≤ d) :
    x+y ∈ band (s-d) (X+2*d) := by
  obtain ⟨hl,hu⟩ := mem_band.mp hx
  rw [abs_le] at hy
  rw [mem_band,Int.cast_add]; constructor <;> linarith

lemma expand_rect {s t d e : ℝ} (hv : v ∈ rect s t X Y) (hw : near d e w) :
    v+w ∈ rect (s-d) (t-e) (X+2*d) (Y+2*e) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hv
  exact mem_product.mpr ⟨expand_band hx hw.1,expand_band hy hw.2⟩

lemma rect_bounds {s t : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    (X-1)*(Y-1) ≤ ((rect s t X Y).card:ℝ) ∧ ((rect s t X Y).card:ℝ) ≤ (X+1)*(Y+1) := by
  obtain ⟨l,u⟩ := band_card (z := s) (zero_le_one.trans hX)
  obtain ⟨l',u'⟩ := band_card (z := t) (zero_le_one.trans hY)
  rw [rect,card_product,Nat.cast_mul]
  exact ⟨mul_le_mul l l' (sub_nonneg.mpr hY) (by positivity),
    mul_le_mul u u' (by positivity) (by linarith)⟩

lemma thin_volume {P T : ℝ} (ha : 0 < a) (hX : 0 < X) (hY : 0 < Y)
    (hp : 0 < P) (ht : P ≤ T) (hm : ¬mesh a b c (X/P) (Y/P)) :
    X*Y ≤ (T+1)*(P+1)*((small a b c (X/T) (Y/T)).card:ℝ)*a := by
  let R := rect 0 0 X Y
  have hu := sum_le_sum (s := mods a)
    (fun r _ => thin_bound (s := 0) (t := 0) hX hY hp ht hm r)
  rw [sum_const,nsmul_eq_mul,mul_comm,show ((mods a).card:ℝ) = a
      by exact_mod_cast mods_card ha] at hu
  have he : ∑ r ∈ mods a, ((slice a b c r R).card:ℝ) = (R.card:ℝ) := by
    exact_mod_cast slice_total (b := b) (c := c) R ha
  apply le_trans _ hu
  rw [he]
  dsimp [R,rect]; rw [card_product,Nat.cast_mul]; gcongr <;> apply band_zero <;> positivity

noncomputable def offAxis (a b c : ℤ) (X Y : ℝ) : Finset Pair := by
  classical
  exact (window X ×ˢ window Y).filter (fun v => a ∣ lin b c v)

lemma offAxis_short (hv : IsRelPrime a (v.1 * v.2)) :
    ((offAxis a (j*v.1^2) (k*v.2^2) X Y).card:ℝ) = short a j k X Y v := by
  classical
  unfold short
  rw [← sum_product' (f := fun x y => if Cong a j k x y v then (1:ℝ) else 0),← sum_filter]
  rw [sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext p
  simp only [offAxis,mem_filter]
  exact and_congr_right fun _ => ⟨fun hd => ⟨hv,hd⟩, fun h => h.res⟩

lemma small_axes (ha : 0 < a) (hb : IsRelPrime a b) (hc : IsRelPrime a c)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((small a b c X Y).card:ℝ) ≤ 1 + 2*X/a + 2*Y/a + (offAxis a b c X Y).card := by
  classical
  let U := {x ∈ window X | a ∣ x}
  let V := {y ∈ window Y | a ∣ y}
  have hs : small a b c X Y ⊆ ({(0,0)} ∪ U.image (fun i => (i,0)) ∪
      V.image (fun i => (0,i))) ∪ offAxis a b c X Y := by
    rintro ⟨x,y⟩ h
    obtain ⟨⟨hx,hy⟩,hd⟩ := mem_small.mp h
    change a ∣ b*x + c*y at hd
    by_cases ex : x = 0
    · subst x
      by_cases ey : y = 0
      · subst y; simp
      · rw [mul_zero,zero_add] at hd
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y,
          mem_filter.mpr ⟨mem_window.mpr ⟨ey,hy⟩,hc.dvd_of_dvd_mul_left hd⟩,rfl⟩))
    · by_cases ey : y = 0
      · subst y; rw [mul_zero,add_zero] at hd
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,
          mem_filter.mpr ⟨mem_window.mpr ⟨ex,hx⟩,hb.dvd_of_dvd_mul_left hd⟩,rfl⟩)))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_window.mpr ⟨ex,hx⟩,mem_window.mpr ⟨ey,hy⟩⟩,hd⟩)
  have h : (small a b c X Y).card ≤ 1+U.card+V.card+(offAxis a b c X Y).card := by
    apply (card_le_card hs).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    refine Nat.add_le_add ?_ card_image_le
    apply (card_union_le _ _).trans
    rw [card_singleton]; exact Nat.add_le_add_left card_image_le _
  have h' : ((small a b c X Y).card:ℝ) ≤ 1+(U.card:ℝ)+V.card+(offAxis a b c X Y).card := by
    exact_mod_cast h
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  exact h'.trans (add_le_add (add_le_add (add_le_add le_rfl
    ((le_div_iff₀ ha').mpr (window_multiples hX ha)))
    ((le_div_iff₀ ha').mpr (window_multiples hY ha))) le_rfl)

private lemma rotate_offAxis (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : IsRelPrime b c) (hY : 0 ≤ Y) {Z : ℝ} (hz : b * X + c * Y ≤ (a : ℝ) * Z) :
    ((offAxis a b c X Y).card:ℝ) ≤ 2*Y/b + (offAxis c b a X Z).card := by
  classical
  let S := offAxis a b c X Y
  let f (v : Pair) := -lin b c v / a
  have rel (v) (hv : v ∈ S) : b*v.1 + c*v.2 + a*f v = 0 := by
    have h := (mem_filter.mp hv).2
    rw [show a * f v = -lin b c v from Int.mul_ediv_cancel_of_dvd (dvd_neg.mpr h)]
    exact add_neg_cancel _
  have hzero : (S.filter fun v => f v = 0).card ≤ {y ∈ window Y | b ∣ y}.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro v hv
      obtain ⟨hv,h0⟩ := mem_filter.mp hv
      have eq := rel _ hv
      rw [h0,mul_zero,add_zero] at eq
      refine mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hv).1).2, hbc.dvd_of_dvd_mul_left ?_⟩
      exact ⟨-v.1, by linear_combination eq⟩
    · intro v hv w hw e
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      obtain ⟨hw,hw'⟩ := mem_filter.mp hw
      have eq := rel _ hv
      rw [hv',e] at eq
      have eq' := rel _ hw
      rw [hw'] at eq'
      exact Prod.ext (mul_left_cancel₀ hb.ne' (by linarith : b*v.1 = b*w.1)) e
  have hrest : (S.filter fun v => f v ≠ 0).card ≤ (offAxis c b a X Z).card := by
    apply card_le_card_of_injOn (fun v => (v.1,f v))
    · intro v hv
      obtain ⟨hv,h0⟩ := mem_filter.mp hv
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hv).1
      have eq := rel _ hv
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_window.mpr ⟨h0,?_⟩⟩,⟨-v.2,?_⟩⟩
      · have he : (a:ℝ)*f v = -((b:ℝ)*v.1 + (c:ℝ)*v.2) := by
          exact_mod_cast (show a*f v = -(b*v.1 + c*v.2) by linarith)
        apply le_of_mul_le_mul_left _ (by exact_mod_cast ha : 0 < (a:ℝ))
        rw [← abs_of_pos (show 0 < (a:ℝ) by positivity),← abs_mul,he,abs_neg,
          abs_of_pos (show 0 < (a:ℝ) by positivity)]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul,abs_of_pos
            (by positivity : 0 < (b:ℝ)),abs_of_pos (by positivity : 0 < (c:ℝ))]
        apply le_trans _ hz
        exact add_le_add (mul_le_mul_of_nonneg_left (mem_window.mp hx).2 (by positivity))
          (mul_le_mul_of_nonneg_left (mem_window.mp hy).2 (by positivity))
      · dsimp [lin]; linear_combination eq
    · intro v hv w hw e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      have eq := rel _ (mem_filter.mp hv).1
      rw [e₁,e₂] at eq
      exact Prod.ext e₁ (mul_left_cancel₀ hc.ne'
          (by linarith [rel _ (mem_filter.mp hw).1] : c*v.2 = c*w.2))
  have h : S.card ≤ {y ∈ window Y | b ∣ y}.card + (offAxis c b a X Z).card := by
    rw [← card_filter_add_card_filter_not (s := S) (fun v => f v = 0)]
    exact Nat.add_le_add hzero hrest
  have h' : (S.card:ℝ) ≤ ({y ∈ window Y | b ∣ y}.card:ℝ) + (offAxis c b a X
      Z).card := by exact_mod_cast h
  exact h'.trans (add_le_add ((le_div_iff₀ (by positivity)).mpr (window_multiples hY hb)) le_rfl)

lemma offAxis_mono {X' Y' : ℝ} (hx : X ≤ X') (hy : Y ≤ Y') :
    (offAxis a b c X Y).card ≤ (offAxis a b c X' Y').card := by
  apply card_le_card
  intro v hv
  obtain ⟨hv,hd⟩ := mem_filter.mp hv
  obtain ⟨hm,hn⟩ := mem_product.mp hv
  obtain ⟨ex,hx'⟩ := mem_window.mp hm
  obtain ⟨ey,hy'⟩ := mem_window.mp hn
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_window.mpr ⟨ex,hx'.trans hx⟩,
    mem_window.mpr ⟨ey,hy'.trans hy⟩⟩,hd⟩

lemma offAxis_swap : (offAxis a b c X Y).card ≤ (offAxis a c b Y X).card := by
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  rintro ⟨x,y⟩ h
  obtain ⟨h,hd⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,?_⟩
  change a ∣ c*y + b*x
  rw [add_comm]; exact hd

lemma upper_box {s t T : ℝ} (ha : 0 < a) (hb : IsRelPrime a b) (hc : IsRelPrime a c)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (ht : 1 ≤ T) (r : ℤ) :
    ((slice a b c r (rect s t X Y)).card:ℝ) ≤
    44*X*Y/a + 4*T*(1+(offAxis a b c (X/T) (Y/T)).card) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hx := zero_lt_one.trans_le hX
  have hy := zero_lt_one.trans_le hY
  have ht' := zero_lt_one.trans_le ht
  by_cases hm : mesh a b c X Y
  · have ht₀ := hm.cover hb
    let R := rect s t X Y
    let W := rect (s-2*X) (t-2*Y) (X+2*(2*X)) (Y+2*(2*Y))
    have hh := (count_transport (S := R) (T := W) ha ht₀
      (fun _ hv _ hw => expand_rect hv hw) r).1
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (le_div_iff₀ ha').mpr
    have hh' : ((slice a b c r R).card:ℝ)*a ≤ (W.card:ℝ) := by exact_mod_cast hh
    apply (hh'.trans (rect_bounds (by linarith) (by linarith)).2).trans
    calc
      _ ≤ 6*X * (6*Y) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith
  · have hm' : ¬mesh a b c (X/1) (Y/1) := by simpa using hm
    apply (thin_bound (s := s) (t := t) hx hy zero_lt_one ht hm' r).trans
    have hs := small_axes (X := X/T) (Y := Y/T) ha hb hc (by positivity) (by positivity)
    calc
      _ ≤ 4*T * (1 + 2*(X/T)/a + 2*(Y/T)/a + (offAxis a b c (X/T) (Y/T)).card) :=
        mul_le_mul (by linarith) hs (by positivity) (by positivity)
      _ = (8*X+8*Y)/a + 4*T*(1+(offAxis a b c (X/T) (Y/T)).card) := by field_simp; ring
      _ ≤ _ := by gcongr; nlinarith

/- With b X + c Y ≤ a Z the off-axis count can be rotated; a ≤ b X absorbs the extra 8 Y / b
into the volume term. -/
lemma upper_rotate {s t Z T : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : IsRelPrime a b) (hac : IsRelPrime a c) (hbc : IsRelPrime b c)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (ht : 1 ≤ T) (r : ℤ)
    (haX : (a : ℝ) ≤ b * X) (hz : b * X + c * Y ≤ (a : ℝ) * Z) :
    ((slice a b c r (rect s t X Y)).card:ℝ) ≤
    52*X*Y/a + 4*T*(1+(offAxis c b a (X/T) (Z/T)).card) := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hy := zero_lt_one.trans_le hY
  have ht' := zero_lt_one.trans_le ht
  have h := rotate_offAxis (X := X/T) (Y := Y/T) (Z := Z/T) ha hb hc hbc (by positivity)
    (by rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]; gcongr)
  apply (upper_box ha hab hac hX hY ht r).trans
  calc
    _ ≤ 44*X*Y/a + 4*T*(1+(2*(Y/T)/b + (offAxis c b a (X/T) (Z/T)).card)) := by gcongr
    _ = (44*X*Y/a + 8*Y/b) + 4*T*(1+(offAxis c b a (X/T) (Z/T)).card) := by field_simp; ring
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right haX hy.le]

end Grid

def Spine.weight (s : Spine) := s.frame.d * s.frame.q

lemma Spine.weight_eq (s : Spine) :
    s.weight = s.r ^ 3 * s.i ^ 2 * s.j ^ 2 * s.k ^ 2 * s.l * s.m * s.n := by
  dsimp [weight,frame]; ring

lemma Fiber.weight_bound (f : Fiber B p t) : ((p.d * p.q:ℤ):ℝ) ≤ 3*B := by
  have h : p.d * p.q = vect p t 1 + vect p t 2 + vect p t 3 := by
    change _ = p.d * (p.a * t.u) + p.d * (p.b * t.v) + p.d * (p.c * t.w)
    rw [← mul_add,← mul_add,f.lin]
  have bound (i) := (le_abs_self _).trans (f.ht i)
  rw [h]; push_cast; linarith [bound 1,bound 2,bound 3]

open Classical in
noncomputable def bases (B : ℝ) : Finset Spine :=
  let I := Icc (1:ℤ) ⌊3*B⌋
  let J := I ×ˢ I ×ˢ I ×ˢ I ×ˢ I ×ˢ I ×ˢ I
  (J.image (fun ⟨r,i,j,k,l,m,n⟩ => Spine.mk r i j k l m n)).filter
    (fun s => Good s ∧ (s.weight:ℝ) ≤ 3*B)

lemma mem_bases : s ∈ bases B ↔ Good s ∧ (s.weight:ℝ) ≤ 3*B := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨g,hw⟩ := h
  have hq : (s.frame.q:ℝ) ≤ 3*B := by
    apply le_trans _ hw
    exact_mod_cast (Int.le_of_dvd (mul_pos g.valid.hd g.valid.hq) (dvd_mul_left _ _))
  have hd {a : ℤ} (ha : 0 < a) (h : a ∣ s.frame.q) : a ∈ Icc 1 ⌊3*B⌋ :=
    mem_Icc.mpr ⟨ha, Int.le_floor.mpr (le_trans (by exact_mod_cast Int.le_of_dvd g.valid.hq h) hq)⟩
  refine mem_image.mpr ⟨(s.r,s.i,s.j,s.k,s.l,s.m,s.n),?_,rfl⟩
  simp only [mem_product]
  refine ⟨hd g.hr ?_,hd g.hi ?_,hd g.hj ?_,hd g.hk ?_,hd g.hl ?_,hd g.hm ?_,hd g.hn ?_⟩
  all_goals dsimp [Spine.frame]
  · exact dvd_mul_right _ _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

def liftPair (p : Frame) (v : Pair) : Triple :=
  ⟨(p.q - Grid.lin p.b p.c v) / p.a,v.1,v.2⟩

lemma lift_eq (h : Valid p) (f : Fiber B p t) : liftPair p (t.v,t.w) = t := by
  have he : p.q - Grid.lin p.b p.c (t.v,t.w) = p.a*t.u := by
    dsimp [Grid.lin]; rw [← f.lin]; ring
  refine Triple.ext ?_ rfl rfl
  dsimp only [liftPair]
  rw [he,Int.mul_ediv_cancel_left _ h.ha.ne']

open Classical in
noncomputable def patch (B : ℝ) (p : Frame) :=
  (Grid.slice p.a p.b p.c p.q (Grid.rect (-B) (-B) (2*B) (2*B))).filter
    (fun v => Fiber B p (liftPair p v))

lemma small_coord {d b x : ℤ} (hd : 0 < d) (hb : 0 < b)
    (h : |((d * (b * x) : ℤ) : ℝ)| ≤ B) : |(x:ℝ)| ≤ B := by
  apply le_trans _ h
  have aux : |x| ≤ |d*(b*x)| := by
    rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_pos hb]
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ b by omega))
      (le_mul_of_one_le_left (mul_nonneg hb.le (abs_nonneg _)) (show 1 ≤ d by omega))
  exact_mod_cast aux


open Classical in
lemma in_patch (h : Valid p) (f : Fiber B p t) : (t.v,t.w) ∈ patch B p := by
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨?_,?_⟩,by rw [lift_eq h f]; exact f⟩
  · have hv := small_coord (x := t.v) h.hd h.hb (f.ht 2)
    have hw := small_coord (x := t.w) h.hd h.hc (f.ht 3)
    simpa only [Grid.rect,mem_product,Grid.mem_band,show -B + 2*B = B
        by ring,← abs_le] using And.intro hv hw
  · refine ⟨-t.u,?_⟩
    dsimp [Grid.lin]; rw [← f.lin]; ring

end Descent

end MathlibExt.NumberTheory.D4CubicSurfaceManinCount.Internal
