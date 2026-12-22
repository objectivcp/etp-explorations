% Do the laws E105, E206, E209 imply E4 in every finite magma? The axioms on multiplications hold in every finite magma.
fof(e105,axiom,![X,Y]: X = m(X,m(m(Y,X),Y))).
fof(e206,axiom,![X,Y]: X = m(m(X,m(X,Y)),Y)).
fof(e209,axiom,![X,Y]: X = m(m(X,m(Y,X)),Y)).
fof(left,axiom,![A]: ((![X,Y]: (m(A,X)=m(A,Y) => X=Y)) <=> (![Y]: ?[X]: m(A,X)=Y))).
fof(right,axiom,![A]: ((![X,Y]: (m(X,A)=m(Y,A) => X=Y)) <=> (![Y]: ?[X]: m(X,A)=Y))).
fof(left_image,axiom,![A]: ((![Y]: ?[Z]: m(A,m(A,Z))=m(A,Y)) => (![Z,W]: (m(A,m(A,Z))=m(A,m(A,W)) => m(A,Z)=m(A,W))))).
fof(right_image,axiom,![A]: ((![Y]: ?[Z]: m(m(Z,A),A)=m(Y,A)) => (![Z,W]: (m(m(Z,A),A)=m(m(W,A),A) => m(Z,A)=m(W,A))))).
fof(goal,conjecture,![X,Y]: X = m(X,Y)).
