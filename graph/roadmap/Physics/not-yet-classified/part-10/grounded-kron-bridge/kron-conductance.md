# Kron Conductance

The Kron-reduced port conductance matrix `K = A - B D⁻¹ Bᵀ`. It is defined for any
resistance values, with Mathlib's matrix inverse, which is `0` on a singular matrix; it is the
Kron elimination of the interior nodes only when the interior block `D` is invertible, as it is
for positive resistances on a connected resistor graph (`groundedKron_correct`).
