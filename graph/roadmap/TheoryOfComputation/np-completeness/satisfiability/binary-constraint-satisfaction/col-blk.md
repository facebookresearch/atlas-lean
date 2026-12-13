# Domain block of one variable

The list obtained from the self-delimiting frame of the
canonical encoding of the palette $[0, 1, 2]$ by replacing each bit $c$ with the two bits
$\mathrm{true}, c$. It has $38$ bits; the self-delimiting frame of the canonical
encoding of the domain list of the binary CSP of a graph on $n$ vertices is $n$ copies
of it followed by $\mathrm{false}$, so the canonical encoding of the instance begins
that way (`bitEncode_cspOfGraph`).
