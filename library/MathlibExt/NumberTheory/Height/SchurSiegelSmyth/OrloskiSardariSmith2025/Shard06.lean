/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 6

The intervals cover scaled abscissae from `9980` to `11527`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends680 : List ℕ :=
  [9988, 9996, 10004, 10012, 10020, 10028, 10036, 10044]

private def ends688 : List ℕ :=
  [10053, 10062, 10070, 10078, 10086, 10094, 10102, 10110]

private def ends696 : List ℕ :=
  [10118, 10126, 10134, 10142, 10150, 10158, 10166, 10174]

private def ends704 : List ℕ :=
  [10182, 10190, 10198, 10206, 10214, 10222, 10230, 10238]

private def ends712 : List ℕ :=
  [10246, 10254, 10262, 10270, 10278, 10286, 10294, 10302]

private def ends720 : List ℕ :=
  [10310, 10318, 10326, 10334, 10342, 10350, 10358, 10366]

private def ends728 : List ℕ :=
  [10374, 10382, 10390, 10398, 10406, 10414, 10422, 10430]

private def ends736 : List ℕ :=
  [10438, 10446, 10454, 10462, 10470, 10478, 10486, 10494]

private def ends744 : List ℕ :=
  [10503, 10512, 10521, 10530, 10539, 10548, 10557, 10566]

private def ends752 : List ℕ :=
  [10575, 10583, 10591, 10599, 10607, 10615, 10623, 10631]

private def ends760 : List ℕ :=
  [10640, 10650, 10663, 10680, 10703, 10737, 10789, 10895]

private def ends768 : List ℕ :=
  [10948, 10983, 11007, 11024, 11036, 11046, 11054, 11062]

private def ends776 : List ℕ :=
  [11070, 11078, 11087, 11097, 11109, 11123, 11139, 11155]

private def ends784 : List ℕ :=
  [11170, 11183, 11194, 11204, 11212, 11220, 11228, 11236]

private def ends792 : List ℕ :=
  [11245, 11257, 11274, 11299, 11334, 11355, 11370, 11382]

private def ends800 : List ℕ :=
  [11391, 11399, 11407, 11415, 11423, 11431, 11440, 11449]

private def ends808 : List ℕ :=
  [11459, 11469, 11479, 11489, 11499, 11509, 11518, 11527]

private theorem checked680 :
    check logs polys 9980 (fourier 9980) ends680 10044 = true := by
  decide +kernel

private theorem checked688 :
    check logs polys 10044 (fourier 10044) ends688 10110 = true := by
  decide +kernel

private theorem checked696 :
    check logs polys 10110 (fourier 10110) ends696 10174 = true := by
  decide +kernel

private theorem checked704 :
    check logs polys 10174 (fourier 10174) ends704 10238 = true := by
  decide +kernel

private theorem checked712 :
    check logs polys 10238 (fourier 10238) ends712 10302 = true := by
  decide +kernel

private theorem checked720 :
    check logs polys 10302 (fourier 10302) ends720 10366 = true := by
  decide +kernel

private theorem checked728 :
    check logs polys 10366 (fourier 10366) ends728 10430 = true := by
  decide +kernel

private theorem checked736 :
    check logs polys 10430 (fourier 10430) ends736 10494 = true := by
  decide +kernel

private theorem checked744 :
    check logs polys 10494 (fourier 10494) ends744 10566 = true := by
  decide +kernel

private theorem checked752 :
    check logs polys 10566 (fourier 10566) ends752 10631 = true := by
  decide +kernel

private theorem checked760 :
    check logs polys 10631 (fourier 10631) ends760 10895 = true := by
  decide +kernel

private theorem checked768 :
    check logs polys 10895 (fourier 10895) ends768 11062 = true := by
  decide +kernel

private theorem checked776 :
    check logs polys 11062 (fourier 11062) ends776 11155 = true := by
  decide +kernel

private theorem checked784 :
    check logs polys 11155 (fourier 11155) ends784 11236 = true := by
  decide +kernel

private theorem checked792 :
    check logs polys 11236 (fourier 11236) ends792 11382 = true := by
  decide +kernel

private theorem checked800 :
    check logs polys 11382 (fourier 11382) ends800 11449 = true := by
  decide +kernel

private theorem checked808 :
    check logs polys 11449 (fourier 11449) ends808 11527 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `9980` and `11527`. -/
public def panels06 : Panels 9980 11527 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends680 checked680) (Panels.block ends688 checked688))
          (Panels.join (Panels.block ends696 checked696) (Panels.block ends704 checked704)))
        (Panels.join
          (Panels.join (Panels.block ends712 checked712) (Panels.block ends720 checked720))
          (Panels.join (Panels.block ends728 checked728) (Panels.block ends736 checked736))))
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends744 checked744) (Panels.block ends752 checked752))
          (Panels.join (Panels.block ends760 checked760) (Panels.block ends768 checked768)))
        (Panels.join
          (Panels.join (Panels.block ends776 checked776) (Panels.block ends784 checked784))
          (Panels.join
            (Panels.block ends792 checked792)
            (Panels.join
              (Panels.block ends800 checked800)
              (Panels.block ends808 checked808))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
