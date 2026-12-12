# The BINARY CSP emitter machine

A multi-stack machine with the labels of the BINARY CSP
emitter as control labels, a Boolean internal state, and the stacks of the emitter. Stacks are
read top first, the counter unit is the counter unit of the SUBSET-SUM emitter, and to prepend a
list to a stack is to push it so that it reads top first. The labels act as follows.

$\mathrm{rdN}$: if $X$ is empty, go to $\mathrm{bad}$; otherwise pop $X$, and if the popped
symbol is $\mathrm{bit}(\mathrm{true})$ push a unit on $N$ and repeat, else go to $\mathrm{ed}$.
$\mathrm{ed}$: go to $\mathrm{fin}$ if $X$ is empty, else to $\mathrm{rdU}$. $\mathrm{rdU}$ and
$\mathrm{rdV}$: as $\mathrm{rdN}$, pushing units on $U$ and on $V$ and continuing at
$\mathrm{rdV}$ and at $\mathrm{cmp}$ respectively.

$\mathrm{cmp}$: pop $U$ and $V$ together, pushing a unit on $H_c$ for each symbol popped from $U$
and on $S_c$ for each symbol popped from $V$, until one of them was empty; go to $\mathrm{rc}(o)$
where $o$ is $<$, $=$ or $>$ according as only $U$, both, or only $V$ was empty.
$\mathrm{rc}(o)$ pops $H_c$ until it is empty, pushing a unit on $U$ for each popped symbol, then
$\mathrm{rcB}(o)$ pops $S_c$ until it is empty, pushing a unit on $V$ for each, and goes to
$\mathrm{rel}(e)$, where $e$ is true exactly when $o$ is $=$. $\mathrm{rel}(e)$: prepend the
relation bits of $e$ to $\mathrm{un}(O)$ and go to $\mathrm{mvV}$.

$\mathrm{mvV}$ pops $V$ until it is empty, pushing a unit on $\mathrm{un}(A)$ for each, and goes
to $\mathrm{binV}(\mathrm{emit}(\mathrm{hv}))$. At $\mathrm{binV}(l)$ the machine runs the
statement at $l$ of the unary-to-binary conversion with framed output on the copies
$\mathrm{un}(k)$, continuing at $\mathrm{mvU}$ where the conversion halts. $\mathrm{mvU}$ and
$\mathrm{binU}(l)$: the same for $U$, continuing at $\mathrm{frm}$. $\mathrm{frm}$: while
$\mathrm{un}(O)$ is nonempty, pop its top bit $c$ and push $\mathrm{true}$ and then $c$ on $Z$;
then push $\mathrm{false}$ on $Z$ and go to $\mathrm{ed}$.

$\mathrm{fin}$: while $Z$ is nonempty, pop its top bit and push it on $O$; then go to
$\mathrm{fz}$. $\mathrm{fz}$: push $\mathrm{false}$ on $O$ and go to $\mathrm{fD}$.
$\mathrm{fD}$ pops $N$ until it is empty, prepending the domain block to $O$ for each popped
symbol, and goes to $\mathrm{done}$. $\mathrm{bad}$: prepend
$(\mathrm{true}, \mathrm{false}, \mathrm{false})$ to $O$ and go to $\mathrm{done}$.
$\mathrm{done}$: halt.
