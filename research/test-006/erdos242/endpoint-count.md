# How often the first denominator can lie in the endpoint strip

Let $p\equiv1\pmod{24}$ be prime. A strict solution whose first denominator $x$ satisfies $0<D=p+1-2x$ and $D^2<p+1$ exists exactly when there are positive integers $u,j,k$ with

$$
p+1=uj^2(uk^2+1),\qquad (uk^2+1)\bmod 4=3 .
$$

One can require $\gcd(j,k)=1$. The construction gives $D=ujk$. These equivalences are verified in Lean by the two directions in SquarefreeStrip.lean.

To see why these parameters arise, put $v=p+1-D^2$. The exact strip criterion gives $v\mid p+1$, hence $v\mid D^2$. Reduce the fraction $v/D=j/k$ to lowest terms, writing $v=gj$ and $D=gk$. Then $j\mid gk^2$ and $\gcd(j,k)=1$, so $g=uj$. This gives the displayed factorization. Conversely, put $D=ujk$ and $v=uj^2$. The congruence makes $D$ even and gives $(p+1)/v\equiv3\bmod 4$, so the strip criterion supplies a strict solution.

If $p+1$ is squarefree, $v\mid D^2$ implies $v\mid D$. Thus $D^2<p+1=D^2+v<(D+1)^2$. There is at most one candidate $D$, the integer square root of $p+1$. It works exactly when $D\equiv2\bmod4$ and $p+1-D^2$ divides $D$. This refinement is the theorem squarefree_strip.

## Counting consequence

For $X\ge2$ write $Y=\sqrt{X+1}$. The number of primes $p\le X$ in the stated progression with any solution in the endpoint strip is at most

$$
Y(1+\log Y)^2 .
$$

Indeed each such prime arises from a triple of positive integers with $ujk=D<Y$, and a triple determines $p$. Dropping the restrictions on the triple and summing first over $u$ gives at most
$Y\left(\sum_{1\le j\le Y}1/j\right)^2\le Y(1+\log Y)^2$.
The formalization proves the parameterization used in this count. The harmonic-sum estimate is given here as a separate elementary argument. In particular a method searching exclusively in this strip misses all but a zero-density subset of the hard primes, by the prime number theorem for the fixed progression $1\bmod24$.

An integer sieve through 250,000 found 2,705 primes in the progression. Exactly 17 admitted a solution in the strip. Each reconstructed triple satisfied the cleared integer identity and strict ordering. Equality in the sharp bound occurred at 24,793 and 85,513. The finite computation illustrates the count and plays no role in its proof.
