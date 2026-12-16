# Event

For target state $q$ and outcome $p$, write $h_k$ for `p.states k`. The `reach` event is
$\{p\mid \exists k,\ h_k.\mathrm{current.state}=q\}$. The `repeated` event is
$\{p\mid \forall m,\ \exists k\ge m,\ h_k.\mathrm{current.state}=q\ \land\
\mathrm{enabled}(h_k.\mathrm{current})\ne\varnothing\}$. Here `enabled` is the enabled edge set
of the fixed model.
