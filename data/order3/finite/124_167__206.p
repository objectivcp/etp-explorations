% Do the laws E124, E167 imply E206 in every finite magma? The axioms on multiplications hold in every finite magma.
fof(e124,axiom,![X,Y]: X = m(Y,m(m(Y,X),X))).
fof(e167,axiom,![X,Y]: X = m(m(Y,X),m(X,Y))).
fof(left,axiom,![A]: ((![X,Y]: (m(A,X)=m(A,Y) => X=Y)) <=> (![Y]: ?[X]: m(A,X)=Y))).
fof(right,axiom,![A]: ((![X,Y]: (m(X,A)=m(Y,A) => X=Y)) <=> (![Y]: ?[X]: m(X,A)=Y))).
fof(goal,conjecture,![X,Y]: X = m(m(X,m(X,Y)),Y)).
