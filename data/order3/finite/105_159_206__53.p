% Do the laws E105, E159, E206 imply E53 in every finite magma? The axioms on multiplications hold in every finite magma.
fof(e105,axiom,![X,Y]: X = m(X,m(m(Y,X),Y))).
fof(e159,axiom,![X,Y]: X = m(m(X,Y),m(Y,X))).
fof(e206,axiom,![X,Y]: X = m(m(X,m(X,Y)),Y)).
fof(left,axiom,![A]: ((![X,Y]: (m(A,X)=m(A,Y) => X=Y)) <=> (![Y]: ?[X]: m(A,X)=Y))).
fof(right,axiom,![A]: ((![X,Y]: (m(X,A)=m(Y,A) => X=Y)) <=> (![Y]: ?[X]: m(X,A)=Y))).
fof(goal,conjecture,![X,Y]: X = m(X,m(Y,m(X,Y)))).
