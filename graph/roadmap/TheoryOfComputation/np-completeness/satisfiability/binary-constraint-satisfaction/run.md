# Run of the 3-COLOR to BINARY CSP machine

Let $x$ be a bit string. Start the BINARY CSP
emitter at its start label with any state bit and with stacks in which the input stack $X$ holds
the bit symbols of $x$, first bit on top, and every other stack is empty. Then within at most
$1000 (|x| + 1)$ steps the machine reaches the label $\mathrm{done}$ with some state bit and
stacks in which the output stack $O$ holds, top first, the image of $x$ under the bit-string
reduction from 3-COLOR to BINARY CONSTRAINT SATISFACTION.
