MACHINE Q1_ref_PO
CONSTANTS T,U,k
PROPERTIES k = 2 & T = 1..k & U = 1..(k*k)

/* obligation preuve de l'initialisation */

  /* [init']  [init]  J */

& ...

  /* Obligation de preuve pour operation set */

  /* quantification universelle sur toutes les variables de la machine, du raffinement et les paramètres de l'opération */
& !(f,v,x,y,b).
  (
    (
      ( 
        I
      & J(v,f)

        /* P */
      & x : T
      & y : T
      & b : BOOL
      )
    =>
      (
        /* P' */
        x : T
      & y : T
      & b : BOOL

      /* [ S' ]  [S]  (J) */
      & ...
      )
    )
  )

  /* Obligation de preuve pour operation flip */

  /* quantification universelle sur toutes les variables de la machine, du raffinement et les paramètres de l'opération */
& !(f,v,x,y).
  (
    (
      ( 
        I
      & J(v,f)

        /* P */
      & x : T
      & y : T
      )
    =>
      (
        /* P' */
        x : T
      & y : T
      /* [ S' ]  [S]  (J) */
      & ...
      )
    )
  )

  /* Obligation de preuve pour operation get */

  /* quantification universelle sur toutes les variables de la machine, du raffinement et les paramètres de l'opération */
& !(f,v,x,y).
  (
    (
      ( 
        I
      & J(v,f)

        /* P */
      & x : T
      & y : T
      )
    =>
      (
        /* P' */
        x : T
      & y : T
      /* [ S' ]  [S]  (s' = s) */
      & ...
      )
    )
  )

DEFINITIONS
 
  J(v,f) ==
    (
    ...
    )
  ;
  I ==
    (
    ...
    )
END