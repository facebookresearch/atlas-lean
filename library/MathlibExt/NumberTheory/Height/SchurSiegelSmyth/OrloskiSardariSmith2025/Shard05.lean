/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 5

The intervals cover scaled abscissae from `8582` to `9980`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends544 : List ℕ :=
  [8591, 8599, 8607, 8615, 8623, 8632, 8643, 8658]

private def ends552 : List ℕ :=
  [8679, 8719, 8738, 8749, 8757, 8765, 8773, 8785]

private def ends560 : List ℕ :=
  [8806, 8843, 8902, 8973, 9014, 9039, 9055, 9066]

private def ends568 : List ℕ :=
  [9074, 9081, 9089, 9098, 9107, 9115, 9122, 9129]

private def ends576 : List ℕ :=
  [9136, 9144, 9153, 9162, 9172, 9182, 9192, 9202]

private def ends584 : List ℕ :=
  [9212, 9222, 9231, 9240, 9249, 9257, 9265, 9273]

private def ends592 : List ℕ :=
  [9281, 9289, 9297, 9305, 9313, 9321, 9329, 9337]

private def ends600 : List ℕ :=
  [9345, 9353, 9361, 9370, 9379, 9388, 9396, 9404]

private def ends608 : List ℕ :=
  [9412, 9420, 9428, 9436, 9444, 9452, 9460, 9468]

private def ends616 : List ℕ :=
  [9476, 9484, 9492, 9500, 9508, 9516, 9524, 9532]

private def ends624 : List ℕ :=
  [9540, 9548, 9556, 9564, 9572, 9580, 9588, 9596]

private def ends632 : List ℕ :=
  [9604, 9612, 9620, 9628, 9636, 9644, 9652, 9660]

private def ends640 : List ℕ :=
  [9668, 9676, 9684, 9692, 9700, 9708, 9716, 9724]

private def ends648 : List ℕ :=
  [9732, 9740, 9748, 9756, 9764, 9772, 9780, 9788]

private def ends656 : List ℕ :=
  [9796, 9804, 9812, 9820, 9828, 9836, 9844, 9852]

private def ends664 : List ℕ :=
  [9860, 9868, 9876, 9884, 9892, 9900, 9908, 9916]

private def ends672 : List ℕ :=
  [9924, 9932, 9940, 9948, 9956, 9964, 9972, 9980]

private theorem checked544 :
    check logs polys 8582 (fourier 8582) ends544 8658 = true := by
  decide +kernel

private theorem checked552 :
    check logs polys 8658 (fourier 8658) ends552 8785 = true := by
  decide +kernel

private theorem checked560 :
    check logs polys 8785 (fourier 8785) ends560 9066 = true := by
  decide +kernel

private theorem checked568 :
    check logs polys 9066 (fourier 9066) ends568 9129 = true := by
  decide +kernel

private theorem checked576 :
    check logs polys 9129 (fourier 9129) ends576 9202 = true := by
  decide +kernel

private theorem checked584 :
    check logs polys 9202 (fourier 9202) ends584 9273 = true := by
  decide +kernel

private theorem checked592 :
    check logs polys 9273 (fourier 9273) ends592 9337 = true := by
  decide +kernel

private theorem checked600 :
    check logs polys 9337 (fourier 9337) ends600 9404 = true := by
  decide +kernel

private theorem checked608 :
    check logs polys 9404 (fourier 9404) ends608 9468 = true := by
  decide +kernel

private theorem checked616 :
    check logs polys 9468 (fourier 9468) ends616 9532 = true := by
  decide +kernel

private theorem checked624 :
    check logs polys 9532 (fourier 9532) ends624 9596 = true := by
  decide +kernel

private theorem checked632 :
    check logs polys 9596 (fourier 9596) ends632 9660 = true := by
  decide +kernel

private theorem checked640 :
    check logs polys 9660 (fourier 9660) ends640 9724 = true := by
  decide +kernel

private theorem checked648 :
    check logs polys 9724 (fourier 9724) ends648 9788 = true := by
  decide +kernel

private theorem checked656 :
    check logs polys 9788 (fourier 9788) ends656 9852 = true := by
  decide +kernel

private theorem checked664 :
    check logs polys 9852 (fourier 9852) ends664 9916 = true := by
  decide +kernel

private theorem checked672 :
    check logs polys 9916 (fourier 9916) ends672 9980 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `8582` and `9980`. -/
public def panels05 : Panels 8582 9980 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends544 checked544) (Panels.block ends552 checked552))
          (Panels.join (Panels.block ends560 checked560) (Panels.block ends568 checked568)))
        (Panels.join
          (Panels.join (Panels.block ends576 checked576) (Panels.block ends584 checked584))
          (Panels.join (Panels.block ends592 checked592) (Panels.block ends600 checked600))))
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends608 checked608) (Panels.block ends616 checked616))
          (Panels.join (Panels.block ends624 checked624) (Panels.block ends632 checked632)))
        (Panels.join
          (Panels.join (Panels.block ends640 checked640) (Panels.block ends648 checked648))
          (Panels.join
            (Panels.block ends656 checked656)
            (Panels.join
              (Panels.block ends664 checked664)
              (Panels.block ends672 checked672))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
