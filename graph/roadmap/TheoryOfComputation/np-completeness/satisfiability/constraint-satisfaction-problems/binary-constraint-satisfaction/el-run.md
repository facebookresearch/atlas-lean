# The domain-value loop

From `el f` with $E$ holding a raw value list $q$, $R$ the
register contents of $u$, and $Y$ and the comparison scratch stacks empty, the machine reaches,
within $8|q| + 2$ steps, `domEmit` if $q$ decodes to a list $D$ and $f$ holds or $u \in D$, and
`no` otherwise; on acceptance $E$, $Y$ and the scratch stacks are empty, $R$ is kept, and every
other stack except the sink is kept.
