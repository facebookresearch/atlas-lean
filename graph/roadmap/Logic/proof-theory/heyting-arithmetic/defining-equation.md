# Defining Equation

The defining equations of the primitive recursive presentations, each universally closed,
where `⟨c⟩` is the function symbol of the presentation `c` and `0` and `S` are those of the
language of arithmetic: `⟨zero⟩ = 0`, `⟨succ⟩(x) = S x`, `⟨get i⟩(x⃗) = xᵢ`,
`⟨comp f g⟩(x⃗) = ⟨f⟩(⟨g 0⟩(x⃗), …, ⟨g (n - 1)⟩(x⃗))`, `⟨prec f g⟩(0, x⃗) = ⟨f⟩(x⃗)` and
`⟨prec f g⟩(S y, x⃗) = ⟨g⟩(y, ⟨prec f g⟩(y, x⃗), x⃗)`.
