# Pair membership after one frame

For a frame with payload $q$ followed by a bit string
$r$: if $q$ starts with a frame $p_0$ followed by $q_0$, the membership of $(u, v)$ is its
membership in $r$, or'ed with whether $p_0$ decodes to $u$ and $q_0$ to $v$; otherwise the
result is `none`.
