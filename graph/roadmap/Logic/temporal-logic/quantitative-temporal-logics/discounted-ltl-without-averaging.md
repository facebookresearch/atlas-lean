# Discounted LTL without averaging

For a set $AP$ of atomic propositions and a set $\mathcal{D}$ of
[discounting functions](discounting-functions.md), the fragment
$\mathrm{LTL}^{\mathrm{disc}}[\mathcal{D}]$ consists of the
[discounted LTL formulas with averaging](discounted-ltl-formulas.md) over $AP$
that contain no occurrence of the average operator $\oplus$, even inside a
subformula. Truth and atoms belong to the fragment. Negation and next require
their operand to belong to it; disjunction, ordinary until and discounted
until require both operands to belong to it.
