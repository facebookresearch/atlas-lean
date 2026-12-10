# Newton Direction

The Newton direction `d` of Step 10, equation (3.2): `d_{I_k} = -[F'(x)]_{I_k I_k}⁻¹ F_{I_k}(x)`
and `d_i = 0` off `I_k`. For a singular restricted Jacobian this uses Mathlib's totalized
matrix inverse, which is zero.
