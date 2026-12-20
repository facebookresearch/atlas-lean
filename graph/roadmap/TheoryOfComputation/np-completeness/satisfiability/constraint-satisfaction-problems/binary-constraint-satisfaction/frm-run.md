# Framing a constraint

For a list $p$ of bits, a Boolean state $v$ and stack contents $S$
in which $\mathrm{un}(O)$ holds $p$, exactly $|p| + 1$ steps of the BINARY CSP emitter lead from
label $\mathrm{frm}$ with state $v$ and stacks $S$ to label $\mathrm{ed}$ with some state and some
stacks $S'$ in which $\mathrm{un}(O)$ is empty, $Z$ holds the reverse of the self-delimiting frame
of $p$ followed by the old contents of $Z$, and every other stack is unchanged.
