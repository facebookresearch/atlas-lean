# Next

For a legal edge `e` out of `c`, `e.next c` has state `e.target` and counter vector
$i \mapsto \operatorname{toNat}(c_i+e_i)$, where $e_i$ is the signed update at coordinate $i$.
