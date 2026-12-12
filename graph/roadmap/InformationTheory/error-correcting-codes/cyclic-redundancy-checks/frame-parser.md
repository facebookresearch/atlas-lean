# Frame Parser

The fixed-length framed parser as a sequential transducer. A
`start` token in any phase aborts the current frame and restarts from
`freshState`. Inside a body, each bit updates the serial CRC register and
the saturating count, and is emitted while fewer than `l` bits have
been received. On `endTok` the parser accepts exactly when the count
is `l + r` and the register is zero. Any other token fails the
frame.
