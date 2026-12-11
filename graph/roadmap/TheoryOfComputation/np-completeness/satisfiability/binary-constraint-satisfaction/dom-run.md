# The domain phase

From `dom` with $D_p$ holding a raw domain list $p$, $W$ a raw
certificate $w$, $Z$ the reversed table of values $\mathit{pre}$, $A$ empty and the work stacks
of the phase empty, the machine reaches, within $8(|p| + |w| + 1) + |\mathrm{tbl}(\mathit{pre})|$
steps, `con` if
`domCheck p w` succeeds and `no` otherwise; on success with values $a$, $A$ holds the table of
$\mathit{pre}$ followed by $a$, $W$ is empty, and every stack other than $D_p$, $W$, $Z$, $A$
and the sink is kept.
