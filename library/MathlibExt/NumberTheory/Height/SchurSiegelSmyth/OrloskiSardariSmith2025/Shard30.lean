/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 30

The intervals cover scaled abscissae from `71112` to `77347`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends3960 : List ℕ :=
  [71169, 71242, 71341, 71482, 71692, 72094, 72323, 72476]

private def ends3968 : List ℕ :=
  [72581, 72656, 72713, 72757, 72794, 72829, 72866, 72907]

private def ends3976 : List ℕ :=
  [72941, 72973, 73003, 73033, 73063, 73095, 73128, 73163]

private def ends3984 : List ℕ :=
  [73200, 73239, 73280, 73322, 73365, 73408, 73451, 73493]

private def ends3992 : List ℕ :=
  [73534, 73575, 73615, 73653, 73691, 73727, 73762, 73797]

private def ends4000 : List ℕ :=
  [73831, 73864, 73897, 73929, 73961, 73993, 74025, 74057]

private def ends4008 : List ℕ :=
  [74089, 74122, 74155, 74188, 74222, 74256, 74290, 74325]

private def ends4016 : List ℕ :=
  [74360, 74395, 74431, 74467, 74503, 74539, 74575, 74611]

private def ends4024 : List ℕ :=
  [74647, 74682, 74717, 74752, 74787, 74821, 74855, 74889]

private def ends4032 : List ℕ :=
  [74923, 74956, 74989, 75022, 75055, 75088, 75121, 75154]

private def ends4040 : List ℕ :=
  [75187, 75221, 75255, 75289, 75324, 75359, 75395, 75432]

private def ends4048 : List ℕ :=
  [75470, 75510, 75552, 75596, 75643, 75694, 75751, 75819]

private def ends4056 : List ℕ :=
  [75876, 75927, 75973, 76016, 76057, 76095, 76132, 76168]

private def ends4064 : List ℕ :=
  [76203, 76237, 76271, 76305, 76339, 76373, 76408, 76443]

private def ends4072 : List ℕ :=
  [76478, 76514, 76550, 76587, 76625, 76663, 76701, 76740]

private def ends4080 : List ℕ :=
  [76779, 76818, 76857, 76896, 76935, 76974, 77013, 77052]

private def ends4088 : List ℕ :=
  [77090, 77128, 77165, 77202, 77239, 77275, 77311, 77347]

private theorem checked3960 :
    check logs polys 71112 (fourier 71112) ends3960 72476 = true := by
  decide +kernel

private theorem checked3968 :
    check logs polys 72476 (fourier 72476) ends3968 72907 = true := by
  decide +kernel

private theorem checked3976 :
    check logs polys 72907 (fourier 72907) ends3976 73163 = true := by
  decide +kernel

private theorem checked3984 :
    check logs polys 73163 (fourier 73163) ends3984 73493 = true := by
  decide +kernel

private theorem checked3992 :
    check logs polys 73493 (fourier 73493) ends3992 73797 = true := by
  decide +kernel

private theorem checked4000 :
    check logs polys 73797 (fourier 73797) ends4000 74057 = true := by
  decide +kernel

private theorem checked4008 :
    check logs polys 74057 (fourier 74057) ends4008 74325 = true := by
  decide +kernel

private theorem checked4016 :
    check logs polys 74325 (fourier 74325) ends4016 74611 = true := by
  decide +kernel

private theorem checked4024 :
    check logs polys 74611 (fourier 74611) ends4024 74889 = true := by
  decide +kernel

private theorem checked4032 :
    check logs polys 74889 (fourier 74889) ends4032 75154 = true := by
  decide +kernel

private theorem checked4040 :
    check logs polys 75154 (fourier 75154) ends4040 75432 = true := by
  decide +kernel

private theorem checked4048 :
    check logs polys 75432 (fourier 75432) ends4048 75819 = true := by
  decide +kernel

private theorem checked4056 :
    check logs polys 75819 (fourier 75819) ends4056 76168 = true := by
  decide +kernel

private theorem checked4064 :
    check logs polys 76168 (fourier 76168) ends4064 76443 = true := by
  decide +kernel

private theorem checked4072 :
    check logs polys 76443 (fourier 76443) ends4072 76740 = true := by
  decide +kernel

private theorem checked4080 :
    check logs polys 76740 (fourier 76740) ends4080 77052 = true := by
  decide +kernel

private theorem checked4088 :
    check logs polys 77052 (fourier 77052) ends4088 77347 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `71112` and `77347`. -/
public def panels30 : Panels 71112 77347 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3960 checked3960)
            (Panels.block ends3968 checked3968))
          (Panels.join
            (Panels.block ends3976 checked3976)
            (Panels.block ends3984 checked3984)))
        (Panels.join
          (Panels.join
            (Panels.block ends3992 checked3992)
            (Panels.block ends4000 checked4000))
          (Panels.join
            (Panels.block ends4008 checked4008)
            (Panels.block ends4016 checked4016))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends4024 checked4024)
            (Panels.block ends4032 checked4032))
          (Panels.join
            (Panels.block ends4040 checked4040)
            (Panels.block ends4048 checked4048)))
        (Panels.join
          (Panels.join
            (Panels.block ends4056 checked4056)
            (Panels.block ends4064 checked4064))
          (Panels.join
            (Panels.block ends4072 checked4072)
            (Panels.join
              (Panels.block ends4080 checked4080)
              (Panels.block ends4088 checked4088))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
