# A sharp upper bound for the first denominator at hard primes

Let $p\equiv1\pmod{24}$ be prime and let $0<x<y<z$ be integers with
$4/p=1/x+1/y+1/z$. Put $D=p+1-2x$. Then $D>0$ and

$$
                       22(p+1)\le 23D^2.
$$

The constant $22/23$ in the inequality $D^2\ge (22/23)(p+1)$ is optimal. Equality occurs at $p=24793$ with $(x,y,z)=(12320,12474,3534490080)$. Within the stated progression, equality is possible precisely at the primes of the form $506k^2-1$. This gives an upper bound on **every** possible first denominator. Existence for an arbitrary prime in the progression remains open.

## Why the endpoint is constrained

Write $d=p-2x$. The previously verified bound $2x<p$ gives $d>0$. If $p\le5d$, the stated inequality follows directly for the hard primes. Otherwise $y<p$. Indeed, if $p\le y<z<2p$, clearing denominators forces $y=p$, and then $3xz=p(x+z)$ forces $p\mid z$, a contradiction. If $y\ge p$ and $z\ge 2p$, the equation gives $x\le 2p/5$.

When $y<p$, only $z$ can be divisible by $p$. Write $z=pl$. Clearing denominators gives $(4l-1)xy=pl(x+y)$, so $4l-1=pt$ for some $t\equiv3\pmod4$. Consequently

$$
                    4txy=(pt+1)(x+y).
$$

In particular $4xy>p(x+y)$, so $x+y\ge p+1$. Also $4xy\le (p+1/3)(x+y)$. If $x+y\ge p+j$, replacing $y$ by $p+j-x$ in this last inequality is valid because $12x>3p+1$. Completing the square gives $3(d+j)^2\ge(3j-1)(p+j)$. Taking $j=1$ gives $d\ge3$ for a hard prime. Taking $j=2$ whenever $x+y\ge p+2$ then yields $(d+1)^2\ge p+2$.

It remains to consider $x+y=p+1$. The exact identity above becomes

$$
                      tD^2=(t-1)(p+1).
$$

No $t<23$ is possible. For $t=3,15$ reduce modulo 3. For $t=7$ the right-hand side is 3 modulo 9, which is not seven times a square modulo 9. For $t=11,19$ the right-hand side is 4 modulo 16, which is not $t$ times a square modulo 16. Thus $t\ge23$, giving the bound.

At equality $22(p+1)=23D^2$, so $22\mid D$ and $p+1=506k^2$ with $D=22k$. Conversely, for every prime of this form in the stated progression the triple

$$
  x=11k(23k-1),\qquad y=11k(23k+1),\qquad z=p(23p+1)/4
$$

attains equality.

## Exact test in the remaining strip

For a candidate positive $x$ with $0<D$ and $D^2<p+1$, put $v=p+1-D^2$. A strict solution exists at $x$ exactly when $v\mid p+1$ and $t=(p+1)/v\equiv3\pmod4$. In this case take $y=p+1-x$ and $z=p(pt+1)/4$. The proof above forces $x+y=p+1$ in this strip, and substitution proves the converse.

## Formal verification

The statements are `hard_sharp_gap`, `attained_sharp_gap`, `equality_family` and `endpoint_strip` in `HalfGap.lean`. The proof was checked with Lean 4.36.0, mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The axiom report consists of `propext`, `Classical.choice` and `Quot.sound`.
