package submit_a1; 

  

import java.io.BufferedReader; 

import java.io.FileReader; 

import java.io.IOException; 

import java.util.ArrayList; 

import dont_submit.AliasQuery; 

import soot.PackManager; 

import soot.Transform; 


  

public class A1 { 

    public static ArrayList<AliasQuery> queryList; 

    public static String[] answers; 

    public static String testFilePath; 

  

    public static void main(String[] args) throws IOException { 

        String[] mainArgs = getOptions(args); 

        populateQueries(); 

         

        // Inject our alias analysis transformer into the Jimple transformation pack. 

        PackManager.v().getPack("jtp").add(new Transform("jtp.ala", new AliasAnalysis())); 

         

        // Run Soot (this will process each method body) 

        soot.Main.main(mainArgs); 

         

        // Print answers. 

        for (String ans : answers) { 

            System.out.println(ans); 

        } 

    } 

  

    static void populateQueries() throws IOException { 

        queryList = new ArrayList<>(); 

        BufferedReader br = new BufferedReader(new FileReader(testFilePath)); 

        String line = br.readLine(); 

        while (line != null) { 

            // Expected format: ClassName:MethodName:var1 alias? var2 

            String[] tokens = line.split(":"); 

            if (tokens.length != 3) 

                throw new IllegalArgumentException("Invalid query format"); 

            String className = tokens[0].trim(); 

            String methName = tokens[1].trim(); 

            String[] parts = tokens[2].trim().split(" "); 

            if (parts.length < 3) 

                throw new IllegalArgumentException("Query must contain two variables separated by 'alias?'"); 

            String leftVar = parts[0].trim(); 

            String rightVar = parts[2].trim(); 

            AliasQuery q = new AliasQuery(className, methName, leftVar, rightVar); 

            System.out.println("Query: " + q); 

            queryList.add(q); 

            line = br.readLine(); 

        } 

        answers = new String[queryList.size()]; 

        br.close(); 

    } 

  

    static String[] getOptions(String args[]) { 

        String classPath = "inputs"; 

        String argumentClass = "P1"; 

        if (System.getProperty("test.file") == null) 

            testFilePath = "queries/Q1.txt"; 

        else 

            testFilePath = System.getProperty("test.file"); 

        if (args.length != 0) { 

            int i = 0; 

            while (i < args.length) { 

                if(args[i].equals("-cp")) { 

                    classPath = args[i+1]; 

                    i += 2; 

                } else if(i == args.length - 1) { 

                    argumentClass = args[i]; 

                    i++; 

                } else { 

                    i++; 

                } 

            } 

        } 

        String[] mainArgs = { 

            "-pp", 

            "-cp", classPath, 

            "-p", "jb", "use-original-names:true", 

            "-app", 

            "-src-prec", "java", 

            argumentClass 

        }; 

        return mainArgs; 

    } 

} 

 