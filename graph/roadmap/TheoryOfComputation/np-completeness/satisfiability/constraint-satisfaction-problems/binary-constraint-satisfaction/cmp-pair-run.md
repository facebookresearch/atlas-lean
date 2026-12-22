# Comparing a pair with the two value registers

From `cmpU f` with $U$, $V$, $F_r$, $Q_r$
holding the register contents of $u$, $w$, $p$, $q$ and the comparison scratch stacks empty, the
machine reaches `pr (f || decide (p = u ∧ q = w))` within $3|rc(p)| + 3|rc(q)| + 8$ steps, with
$U$ and $V$ kept, $F_r$, $Q_r$ and the scratch stacks empty, and every other stack except the
sink kept.
